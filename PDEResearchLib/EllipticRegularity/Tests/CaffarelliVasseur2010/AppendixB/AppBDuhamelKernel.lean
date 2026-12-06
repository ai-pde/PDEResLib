import PDEResearchLib.EllipticRegularity.Tests.CaffarelliVasseur2010.AppendixB.AppBDefs

/-!
# Appendix B, Duhamel formula: calculus of the Poisson kernel

`P_τ(x) = c_N τ ρ^{−(N+1)/2}`, `ρ = |x|² + τ²` (`halfSpacePoissonKernel`). We record

* `dtP τ x = ∂_τ P_τ(x) = c_N ρ^{−(N+1)/2} − (N+1) c_N τ² ρ^{−(N+3)/2}`;
* `hasDerivAt_poissonKernel_shift` — `∂_τ [P_τ(z + τc)] = ∂_τP_τ(z + τc) + ⟨∇P_τ(z + τc), c⟩`;
* `hasFDerivAt_poissonKernel` — `∇ₓP_τ = gradP τ`;
* pointwise bounds `|∂_τP|, |∇P| ≲ ρ^{−(N+1)/2}` and the Peetre-type bound
  `ρ(τ, z + τc) ≥ (1 + |z|²)/K` for `τ ∈ [a, b]`, `a > 0`;
* `hasDerivAt_integral_poissonKernel_shift` — differentiation under the integral of
  `τ ↦ ∫ P_τ(z + τc) F(z) dz` for bounded `F`;
* the moments `∫ P_τ |z|^α = τ^α M` and `∫ |∇P_τ| |z|^α = τ^{α−1} M'` (scaling), and
  `∫ ∇P_τ = 0`.
-/

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace

open PDEResLib.Laplace (halfSpacePoissonKernel halfSpacePoissonKernel_nonneg
  integrable_halfSpacePoissonKernel integral_halfSpacePoissonKernel
  measurable_halfSpacePoissonKernel_uncurry)
noncomputable section

namespace CaffarelliVasseur2010

variable {N : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin N)

/-- `∂_τ P_τ(x) = c_N ρ^{−(N+1)/2} − (N+1) c_N τ² ρ^{−(N+3)/2}`, `ρ = |x|² + τ²`. -/
def dtP (τ : ℝ) (x : E) : ℝ :=
  lapConst N * (‖x‖ ^ 2 + τ ^ 2) ^ (-((N : ℝ) + 1) / 2) -
    ((N : ℝ) + 1) * lapConst N * τ ^ 2 * (‖x‖ ^ 2 + τ ^ 2) ^ (-((N : ℝ) + 3) / 2)

/-- `c_N > 0`. -/
theorem lapConst_pos (N : ℕ) : 0 < lapConst N :=
  div_pos (Real.Gamma_pos_of_pos (by positivity)) (Real.rpow_pos_of_pos Real.pi_pos _)

/-- `P_τ(x) = c_N τ ρ^{−(N+1)/2}`. -/
theorem poissonKernel_eq_rpow (τ : ℝ) (x : E) :
    halfSpacePoissonKernel E τ x =
      lapConst N * τ * (‖x‖ ^ 2 + τ ^ 2) ^ (-((N : ℝ) + 1) / 2) := by
  rw [halfSpacePoissonKernel, finrank_euclideanSpace_fin]
  show lapConst N * τ / (‖x‖ ^ 2 + τ ^ 2) ^ (((N : ℝ) + 1) / 2) = _
  rw [div_eq_mul_inv, ← Real.rpow_neg (by positivity), neg_div]

/-- `ρ^{−(N+3)/2} = ρ^{−(N+1)/2} ρ⁻¹`. -/
theorem rpow_neg_add_three {ρ : ℝ} (hρ : 0 < ρ) :
    ρ ^ (-((N : ℝ) + 3) / 2) = ρ ^ (-((N : ℝ) + 1) / 2) * ρ⁻¹ := by
  rw [← Real.rpow_neg_one, ← Real.rpow_add hρ]; congr 1; ring

/-- `(τ, x) ↦ ∇P_τ(x)` is measurable. -/
theorem measurable_gradP : Measurable (fun p : ℝ × E => gradP p.1 p.2) := by
  unfold gradP; fun_prop

/-- `(τ, x) ↦ ∂_τP_τ(x)` is measurable. -/
theorem measurable_dtP : Measurable (fun p : ℝ × E => dtP p.1 p.2) := by
  unfold dtP; fun_prop

/-- **`τ`-derivative along a moving point**: `∂_τ [P_τ(z + τc)] = ∂_τP + ⟨∇P, c⟩` at `z + τc`. -/
theorem hasDerivAt_poissonKernel_shift (c z : E) {τ : ℝ} (hτ : 0 < τ) :
    HasDerivAt (fun τ => halfSpacePoissonKernel E τ (z + τ • c))
      (dtP τ (z + τ • c) + ⟪gradP τ (z + τ • c), c⟫) τ := by
  simp_rw [poissonKernel_eq_rpow]
  set x := z + τ • c
  have hx : HasDerivAt (fun τ : ℝ => z + τ • c) c τ := by
    simpa using ((hasDerivAt_id τ).smul_const c).const_add z
  have hρ : HasDerivAt (fun τ : ℝ => ‖z + τ • c‖ ^ 2 + τ ^ 2) (2 * ⟪x, c⟫ + 2 * τ) τ := by
    refine (hx.norm_sq.add (hasDerivAt_pow 2 τ)).congr_deriv ?_
    simp [x]
  have hρ0 : 0 < ‖x‖ ^ 2 + τ ^ 2 := by positivity
  have hr := hρ.rpow_const (p := -((N : ℝ) + 1) / 2) (Or.inl hρ0.ne')
  refine (HasDerivAt.mul ((hasDerivAt_id' τ).const_mul (lapConst N)) hr).congr_deriv ?_
  simp only [dtP, gradP, inner_smul_left, mul_one, RCLike.conj_to_real]
  have he : -((N : ℝ) + 1) / 2 - 1 = -((N : ℝ) + 3) / 2 := by ring
  rw [he]
  ring

/-- **Spatial gradient**: `∇ₓ P_τ = gradP τ`. -/
theorem hasFDerivAt_poissonKernel {τ : ℝ} (hτ : 0 < τ) (x : E) :
    HasFDerivAt (halfSpacePoissonKernel E τ) (innerSL ℝ (gradP τ x)) x := by
  have hfun : halfSpacePoissonKernel E τ =
      fun x : E => lapConst N * τ * (‖x‖ ^ 2 + τ ^ 2) ^ (-((N : ℝ) + 1) / 2) :=
    funext (poissonKernel_eq_rpow τ)
  rw [hfun]
  have hρ0 : 0 < ‖x‖ ^ 2 + τ ^ 2 := by positivity
  have h1 : HasFDerivAt (fun x : E => ‖x‖ ^ 2 + τ ^ 2) (2 • innerSL ℝ x) x := by
    simpa using (hasFDerivAt_id x).norm_sq.add_const (τ ^ 2)
  refine ((h1.rpow_const (p := -((N : ℝ) + 1) / 2) (Or.inl hρ0.ne')).const_mul
    (lapConst N * τ)).congr_fderiv ?_
  refine ContinuousLinearMap.ext fun v => ?_
  simp only [innerSL_apply_apply, gradP, inner_smul_left, RCLike.conj_to_real,
    smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
  have he : -((N : ℝ) + 1) / 2 - 1 = -((N : ℝ) + 3) / 2 := by ring
  rw [he]
  ring

/-- `|∂_τ P_τ(x)| ≤ (N+2) c_N ρ^{−(N+1)/2}`. -/
theorem abs_dtP_le {τ : ℝ} (hτ : 0 < τ) (x : E) :
    |dtP τ x| ≤ ((N : ℝ) + 2) * lapConst N * (‖x‖ ^ 2 + τ ^ 2) ^ (-((N : ℝ) + 1) / 2) := by
  have hρ0 : 0 < ‖x‖ ^ 2 + τ ^ 2 := by positivity
  set ρ := ‖x‖ ^ 2 + τ ^ 2
  have hc := lapConst_pos N
  have hR : 0 < ρ ^ (-((N : ℝ) + 1) / 2) := Real.rpow_pos_of_pos hρ0 _
  have hq : τ ^ 2 * ρ⁻¹ ≤ 1 := by
    rw [mul_inv_le_iff₀ hρ0]; simp only [ρ]; nlinarith [sq_nonneg ‖x‖]
  have hq0 : 0 ≤ τ ^ 2 * ρ⁻¹ := by positivity
  rw [dtP, rpow_neg_add_three hρ0]
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  rw [abs_le]; constructor
  · have : ((N : ℝ) + 1) * lapConst N * τ ^ 2 * (ρ ^ (-((N : ℝ) + 1) / 2) * ρ⁻¹) =
        ((N : ℝ) + 1) * lapConst N * ρ ^ (-((N : ℝ) + 1) / 2) * (τ ^ 2 * ρ⁻¹) := by ring
    rw [this]
    nlinarith [mul_pos hc hR, mul_le_mul_of_nonneg_left hq
      (by positivity : (0 : ℝ) ≤ ((N : ℝ) + 1) * lapConst N * ρ ^ (-((N : ℝ) + 1) / 2))]
  · nlinarith [mul_pos hc hR, mul_nonneg (mul_nonneg (by positivity : (0 : ℝ) ≤ (N : ℝ) + 1)
      (mul_pos hc hR).le) hq0]

/-- `|∇P_τ(x)| ≤ (N+1) c_N ρ^{−(N+1)/2}`. -/
theorem norm_gradP_le {τ : ℝ} (hτ : 0 < τ) (x : E) :
    ‖gradP τ x‖ ≤ ((N : ℝ) + 1) * lapConst N * (‖x‖ ^ 2 + τ ^ 2) ^ (-((N : ℝ) + 1) / 2) := by
  have hρ0 : 0 < ‖x‖ ^ 2 + τ ^ 2 := by positivity
  set ρ := ‖x‖ ^ 2 + τ ^ 2
  have hc := lapConst_pos N
  have hR : 0 < ρ ^ (-((N : ℝ) + 1) / 2) := Real.rpow_pos_of_pos hρ0 _
  have hq : τ * ‖x‖ * ρ⁻¹ ≤ 1 := by
    rw [mul_inv_le_iff₀ hρ0]; simp only [ρ]; nlinarith [sq_nonneg (‖x‖ - τ)]
  rw [gradP, norm_smul, rpow_neg_add_three hρ0, Real.norm_eq_abs]
  have : |-((N : ℝ) + 1) * lapConst N * τ * (ρ ^ (-((N : ℝ) + 1) / 2) * ρ⁻¹)| * ‖x‖ =
      ((N : ℝ) + 1) * lapConst N * ρ ^ (-((N : ℝ) + 1) / 2) * (τ * ‖x‖ * ρ⁻¹) := by
    rw [abs_of_nonpos (by
      have : 0 ≤ ((N : ℝ) + 1) * lapConst N * τ * (ρ ^ (-((N : ℝ) + 1) / 2) * ρ⁻¹) := by positivity
      linarith)]
    ring
  rw [this]
  exact mul_le_of_le_one_right (by positivity) hq

/-- **Peetre-type bound**: for `0 < a ≤ τ ≤ b`, `(|z + τc|² + τ²)^{−s} ≤ K^s (1 + |z|²)^{−s}` with
`K = 2 + (1 + 2b²|c|²)/a²`. -/
theorem rpow_shift_le {a b τ s : ℝ} (ha : 0 < a) (haτ : a ≤ τ) (hτb : τ ≤ b) (hs : 0 ≤ s)
    (c z : E) :
    (‖z + τ • c‖ ^ 2 + τ ^ 2) ^ (-s) ≤
      (2 + (1 + 2 * b ^ 2 * ‖c‖ ^ 2) / a ^ 2) ^ s * (1 + ‖z‖ ^ 2) ^ (-s) := by
  set K := 2 + (1 + 2 * b ^ 2 * ‖c‖ ^ 2) / a ^ 2
  have hK : 0 < K := by positivity
  have hτ : 0 < τ := ha.trans_le haτ
  set x := z + τ • c
  have hz : ‖z‖ ≤ ‖x‖ + τ * ‖c‖ := by
    have : z = x - τ • c := by simp [x]
    rw [this]
    calc ‖x - τ • c‖ ≤ ‖x‖ + ‖τ • c‖ := norm_sub_le _ _
      _ = ‖x‖ + τ * ‖c‖ := by rw [norm_smul, Real.norm_of_nonneg hτ.le]
  have hz2 : 1 + ‖z‖ ^ 2 ≤ K * (‖x‖ ^ 2 + τ ^ 2) := by
    have h1 : ‖z‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * b ^ 2 * ‖c‖ ^ 2 := by
      have hτc : τ * ‖c‖ ≤ b * ‖c‖ := mul_le_mul_of_nonneg_right hτb (norm_nonneg _)
      have := norm_nonneg z
      nlinarith [sq_nonneg (‖x‖ - τ * ‖c‖), mul_nonneg hτ.le (norm_nonneg c)]
    have h2 : (1 + 2 * b ^ 2 * ‖c‖ ^ 2) ≤ (1 + 2 * b ^ 2 * ‖c‖ ^ 2) / a ^ 2 * τ ^ 2 := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha.le haτ 2) (by positivity)
    have hQ0 : 0 ≤ (1 + 2 * b ^ 2 * ‖c‖ ^ 2) / a ^ 2 := by positivity
    calc 1 + ‖z‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + (1 + 2 * b ^ 2 * ‖c‖ ^ 2) / a ^ 2 * τ ^ 2 := by linarith
      _ ≤ K * (‖x‖ ^ 2 + τ ^ 2) := by
        simp only [K]; nlinarith [mul_nonneg hQ0 (sq_nonneg ‖x‖), sq_nonneg τ]
  calc (‖x‖ ^ 2 + τ ^ 2) ^ (-s) ≤ (K⁻¹ * (1 + ‖z‖ ^ 2)) ^ (-s) := by
        apply Real.rpow_le_rpow_of_nonpos (by positivity) _ (by linarith)
        rw [inv_mul_le_iff₀ hK]; exact hz2
    _ = K ^ s * (1 + ‖z‖ ^ 2) ^ (-s) := by
        rw [Real.mul_rpow (by positivity) (by positivity), Real.inv_rpow hK.le, Real.rpow_neg hK.le,
          inv_inv]

/-- `(1 + |z|²)^{−(N+1)/2}` is integrable on `ℝᴺ`. -/
theorem integrable_one_add_sq_rpow (N : ℕ) :
    Integrable (fun z : EuclideanSpace ℝ (Fin N) => (1 + ‖z‖ ^ 2) ^ (-((N : ℝ) + 1) / 2)) := by
  have := integrable_rpow_neg_one_add_norm_sq
    (μ := (volume : Measure (EuclideanSpace ℝ (Fin N)))) (r := (N : ℝ) + 1) (by simp)
  simpa [neg_div] using this

/-- Uniform bound for the derivative kernel on `τ ∈ [a, b]`. -/
theorem abs_dtP_add_inner_le {a b τ : ℝ} (ha : 0 < a) (haτ : a ≤ τ) (hτb : τ ≤ b) (c z : E) :
    |dtP τ (z + τ • c) + ⟪gradP τ (z + τ • c), c⟫| ≤
      ((N : ℝ) + 2) * lapConst N * (1 + ‖c‖) *
        (2 + (1 + 2 * b ^ 2 * ‖c‖ ^ 2) / a ^ 2) ^ (((N : ℝ) + 1) / 2) *
          (1 + ‖z‖ ^ 2) ^ (-((N : ℝ) + 1) / 2) := by
  have hτ : 0 < τ := ha.trans_le haτ
  set x := z + τ • c
  set R := (‖x‖ ^ 2 + τ ^ 2) ^ (-((N : ℝ) + 1) / 2)
  have hP := rpow_shift_le ha haτ hτb (s := ((N : ℝ) + 1) / 2) (by positivity) c z
  rw [← neg_div] at hP
  have hc := lapConst_pos N
  have h1 := abs_dtP_le hτ x
  have h2 : |⟪gradP τ x, c⟫| ≤ ((N : ℝ) + 1) * lapConst N * R * ‖c‖ :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (norm_gradP_le hτ x)
      (norm_nonneg _))
  have hR0 : 0 ≤ R := Real.rpow_nonneg (by positivity) _
  calc _ ≤ |dtP τ x| + |⟪gradP τ x, c⟫| := abs_add_le _ _
    _ ≤ ((N : ℝ) + 2) * lapConst N * (1 + ‖c‖) * R := by
        nlinarith [norm_nonneg c, mul_nonneg (mul_nonneg hc.le hR0) (norm_nonneg c)]
    _ ≤ _ := by
        rw [mul_assoc _ _ ((1 + ‖z‖ ^ 2) ^ _)]
        exact mul_le_mul_of_nonneg_left hP (by positivity)

/-- Integrability of `P_τ(· + v)` and its mass. -/
theorem integrable_poissonKernel_add {τ : ℝ} (hτ : 0 < τ) (v : E) :
    Integrable (fun z => halfSpacePoissonKernel E τ (z + v)) :=
  (integrable_halfSpacePoissonKernel hτ).comp_add_right v

/-- `∫ P_τ(z + v) dz = 1`. -/
theorem integral_poissonKernel_add {τ : ℝ} (hτ : 0 < τ) (v : E) :
    ∫ z, halfSpacePoissonKernel E τ (z + v) = 1 := by
  rw [integral_add_right_eq_self (fun z => halfSpacePoissonKernel E τ z) v,
    integral_halfSpacePoissonKernel hτ]

/-- **Differentiation under the integral**: for bounded measurable `F` and `τ₀ > 0`,
`d/dτ ∫ P_τ(z + τc) F(z) dz = ∫ (∂_τP + ⟨∇P, c⟩)(z + τc) F(z) dz`. -/
theorem hasDerivAt_integral_poissonKernel_shift (c : E) {F : E → ℝ}
    (hF : AEStronglyMeasurable F volume) {B : ℝ} (hB : ∀ z, |F z| ≤ B) {τ₀ : ℝ} (hτ₀ : 0 < τ₀) :
    HasDerivAt (fun τ => ∫ z, halfSpacePoissonKernel E τ (z + τ • c) * F z)
      (∫ z, (dtP τ₀ (z + τ₀ • c) + ⟪gradP τ₀ (z + τ₀ • c), c⟫) * F z) τ₀ := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  set M := ((N : ℝ) + 2) * lapConst N * (1 + ‖c‖) *
    (2 + (1 + 2 * (3 * τ₀ / 2) ^ 2 * ‖c‖ ^ 2) / (τ₀ / 2) ^ 2) ^ (((N : ℝ) + 1) / 2)
  have hM0 : 0 ≤ M := by have := lapConst_pos N; positivity
  have hball : ∀ τ ∈ Metric.ball τ₀ (τ₀ / 2), τ₀ / 2 ≤ τ ∧ τ ≤ 3 * τ₀ / 2 := fun τ hτ => by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hτ
    constructor <;> linarith [hτ.1, hτ.2]
  have hmeas : ∀ τ, AEStronglyMeasurable
      (fun z => halfSpacePoissonKernel E τ (z + τ • c) * F z) volume := fun τ =>
    ((measurable_halfSpacePoissonKernel_uncurry.comp (measurable_const.prodMk
      (measurable_id.add_const _))).aestronglyMeasurable).mul hF
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (bound := fun z => M * (1 + ‖z‖ ^ 2) ^ (-((N : ℝ) + 1) / 2) * B)
    (F' := fun τ z => (dtP τ (z + τ • c) + ⟪gradP τ (z + τ • c), c⟫) * F z)
    (Metric.ball_mem_nhds τ₀ (by positivity : 0 < τ₀ / 2))
    (Eventually.of_forall hmeas) ?_ ?_ ?_ ?_ ?_).2
  · refine Integrable.mono' ((integrable_poissonKernel_add hτ₀ (τ₀ • c)).mul_const B)
      (hmeas τ₀) (ae_of_all _ fun z => ?_)
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (halfSpacePoissonKernel_nonneg hτ₀.le _)]
    exact mul_le_mul_of_nonneg_left (hB z) (halfSpacePoissonKernel_nonneg hτ₀.le _)
  · have h1 : Measurable fun z : E => dtP τ₀ (z + τ₀ • c) := by unfold dtP; fun_prop
    have h2 : Measurable fun z : E => ⟪gradP τ₀ (z + τ₀ • c), c⟫ := by unfold gradP; fun_prop
    exact ((h1.add h2).aestronglyMeasurable).mul hF
  · refine ae_of_all _ fun z τ hτ => ?_
    obtain ⟨h1, h2⟩ := hball τ hτ
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    exact mul_le_mul (abs_dtP_add_inner_le (by positivity) h1 h2 c z) (hB z) (abs_nonneg _)
      (by positivity)
  · exact ((integrable_one_add_sq_rpow N).const_mul M).mul_const B
  · refine ae_of_all _ fun z τ hτ => ?_
    have hτ0 : 0 < τ := (show 0 < τ₀ / 2 by positivity).trans_le (hball τ hτ).1
    exact (hasDerivAt_poissonKernel_shift c z hτ0).mul_const (F z)

/-- `∇P_τ` is odd. -/
theorem gradP_neg (τ : ℝ) (x : E) : gradP τ (-x) = -gradP τ x := by
  simp [gradP, norm_neg, smul_neg]

/-- `|∇P_τ|` is integrable. -/
theorem integrable_gradP {τ : ℝ} (hτ : 0 < τ) : Integrable (gradP (N := N) τ) := by
  refine Integrable.mono' (((integrable_one_add_sq_rpow N).const_mul
    (((N : ℝ) + 1) * lapConst N * (2 + (1 + 2 * τ ^ 2 * ‖(0 : E)‖ ^ 2) / τ ^ 2) ^
      (((N : ℝ) + 1) / 2)))) (measurable_gradP.comp (measurable_const.prodMk
        measurable_id)).aestronglyMeasurable (ae_of_all _ fun z => ?_)
  have h := rpow_shift_le hτ le_rfl le_rfl (s := ((N : ℝ) + 1) / 2) (by positivity) 0 z
  simp only [smul_zero, add_zero] at h
  rw [← neg_div] at h
  refine (norm_gradP_le hτ z).trans ?_
  simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
    add_zero] at h ⊢
  rw [mul_assoc _ _ ((1 + ‖z‖ ^ 2) ^ _)]
  exact mul_le_mul_of_nonneg_left h (by have := lapConst_pos N; positivity)

/-- `∫ ∇P_τ = 0`. -/
theorem integral_gradP (τ : ℝ) : ∫ x, gradP (N := N) τ x = 0 := by
  have h := integral_neg_eq_self (fun x => gradP (N := N) τ x) volume
  simp only [gradP_neg, integral_neg] at h
  have h2 : (2 : ℝ) • ∫ x, gradP (N := N) τ x = 0 := by
    rw [two_smul]; nth_rw 1 [← h]; exact neg_add_cancel _
  exact (smul_eq_zero.mp h2).resolve_left two_ne_zero

/-! ### Moments, by scaling -/

/-- `|z|^β ≤ (1 + |z|²)^{β/2}` for `β ≥ 0`. -/
theorem norm_rpow_le_one_add_sq {β : ℝ} (hβ : 0 ≤ β) (z : E) :
    ‖z‖ ^ β ≤ (1 + ‖z‖ ^ 2) ^ (β / 2) := by
  have h : ‖z‖ ≤ (1 + ‖z‖ ^ 2) ^ ((1 : ℝ) / 2) := by
    rw [← Real.sqrt_eq_rpow, Real.le_sqrt (norm_nonneg _) (by positivity)]; linarith
  calc ‖z‖ ^ β ≤ ((1 + ‖z‖ ^ 2) ^ ((1 : ℝ) / 2)) ^ β :=
        Real.rpow_le_rpow (norm_nonneg _) h hβ
    _ = _ := by rw [← Real.rpow_mul (by positivity)]; ring_nf

/-- Scaling: `P_τ(z) = τ^{−N} P_1(z/τ)`. -/
theorem poissonKernel_scale {τ : ℝ} (hτ : 0 < τ) (z : E) :
    halfSpacePoissonKernel E τ z =
      (τ ^ N)⁻¹ * halfSpacePoissonKernel E 1 (τ⁻¹ • z) := by
  rw [poissonKernel_eq_rpow, poissonKernel_eq_rpow, norm_smul, Real.norm_of_nonneg (by positivity)]
  have h : (τ⁻¹ * ‖z‖) ^ 2 + 1 ^ 2 = (τ ^ 2)⁻¹ * (‖z‖ ^ 2 + τ ^ 2) := by
    field_simp
  have key : ((τ ^ 2)⁻¹) ^ (-((N : ℝ) + 1) / 2) = τ ^ (N + 1) := by
    rw [Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity), ← Real.rpow_natCast τ 2,
      ← Real.rpow_mul hτ.le, ← Real.rpow_natCast τ (N + 1)]
    congr 1; push_cast; ring
  rw [h, Real.mul_rpow (by positivity) (by positivity), key]
  field_simp
  ring

/-- Scaling: `∇P_τ(z) = τ^{−N−1} ∇P_1(z/τ)`. -/
theorem gradP_scale {τ : ℝ} (hτ : 0 < τ) (z : E) :
    gradP τ z = (τ ^ (N + 1))⁻¹ • gradP 1 (τ⁻¹ • z) := by
  simp only [gradP, smul_smul, norm_smul, Real.norm_of_nonneg (inv_pos.2 hτ).le]
  congr 1
  have h : (τ⁻¹ * ‖z‖) ^ 2 + 1 ^ 2 = (τ ^ 2)⁻¹ * (‖z‖ ^ 2 + τ ^ 2) := by
    field_simp
  have key : ((τ ^ 2)⁻¹) ^ (-((N : ℝ) + 3) / 2) = τ ^ (N + 3) := by
    rw [Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity), ← Real.rpow_natCast τ 2,
      ← Real.rpow_mul hτ.le, ← Real.rpow_natCast τ (N + 3)]
    congr 1; push_cast; ring
  rw [h, Real.mul_rpow (by positivity) (by positivity), key]
  field_simp
  ring

/-- `P_1(z) |z|^α` is integrable for `0 ≤ α < 1`. -/
theorem integrable_poissonKernel_one_mul_rpow {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    Integrable (fun z : E => halfSpacePoissonKernel E 1 z * ‖z‖ ^ α) := by
  have hI := integrable_rpow_neg_one_add_norm_sq
    (μ := (volume : Measure (EuclideanSpace ℝ (Fin N)))) (r := (N : ℝ) + 1 - α) (by simp; linarith)
  refine Integrable.mono' (hI.const_mul (lapConst N)) (by
    exact ((measurable_halfSpacePoissonKernel_uncurry.comp (measurable_const.prodMk
        measurable_id)).mul
      (by fun_prop)).aestronglyMeasurable) (ae_of_all _ fun z => ?_)
  rw [poissonKernel_eq_rpow, norm_mul, Real.norm_of_nonneg (by have := lapConst_pos N; positivity),
    Real.norm_of_nonneg (by positivity)]
  have h := norm_rpow_le_one_add_sq hα0 z
  have hc := lapConst_pos N
  calc lapConst N * 1 * (‖z‖ ^ 2 + 1 ^ 2) ^ (-((N : ℝ) + 1) / 2) * ‖z‖ ^ α
      ≤ lapConst N * (1 + ‖z‖ ^ 2) ^ (-((N : ℝ) + 1) / 2) * (1 + ‖z‖ ^ 2) ^ (α / 2) := by
        rw [one_pow, mul_one, add_comm (‖z‖ ^ 2)]
        exact mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by
        rw [mul_assoc, ← Real.rpow_add (by positivity)]; congr 2; ring

/-- `|∇P_1(z)| |z|^α` is integrable for `0 ≤ α < 1`. -/
theorem integrable_norm_gradP_one_mul_rpow {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    Integrable (fun z : E => ‖gradP 1 z‖ * ‖z‖ ^ α) := by
  have hI := integrable_rpow_neg_one_add_norm_sq
    (μ := (volume : Measure (EuclideanSpace ℝ (Fin N)))) (r := (N : ℝ) + 2 - α) (by simp; linarith)
  refine Integrable.mono' (hI.const_mul (((N : ℝ) + 1) * lapConst N)) (by
    exact ((measurable_gradP.comp (measurable_const.prodMk measurable_id)).norm.mul
      (by fun_prop)).aestronglyMeasurable) (ae_of_all _ fun z => ?_)
  have hc := lapConst_pos N
  have hρ : (0 : ℝ) < ‖z‖ ^ 2 + 1 ^ 2 := by positivity
  rw [norm_mul, norm_norm, Real.norm_of_nonneg (by positivity), gradP, norm_smul, Real.norm_eq_abs,
    abs_of_nonpos (by
      have : 0 ≤ ((N : ℝ) + 1) * lapConst N * 1 * (‖z‖ ^ 2 + 1 ^ 2) ^ (-((N : ℝ) + 3) / 2) := by
        positivity
      linarith)]
  have h := norm_rpow_le_one_add_sq (by linarith : (0 : ℝ) ≤ 1 + α) z
  rw [Real.rpow_add' (norm_nonneg _) (by linarith), Real.rpow_one] at h
  rw [one_pow, add_comm (‖z‖ ^ 2)] at hρ ⊢
  calc -(-((N : ℝ) + 1) * lapConst N * 1 * (1 + ‖z‖ ^ 2) ^ (-((N : ℝ) + 3) / 2)) * ‖z‖ * ‖z‖ ^ α
      = ((N : ℝ) + 1) * lapConst N * (1 + ‖z‖ ^ 2) ^ (-((N : ℝ) + 3) / 2) * (‖z‖ * ‖z‖ ^ α) := by
        ring
    _ ≤ ((N : ℝ) + 1) * lapConst N * (1 + ‖z‖ ^ 2) ^ (-((N : ℝ) + 3) / 2) *
          (1 + ‖z‖ ^ 2) ^ ((1 + α) / 2) := mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by
        rw [mul_assoc _ ((1 + ‖z‖ ^ 2) ^ _), ← Real.rpow_add hρ]; congr 2; ring

/-- `∫ P_τ |z|^α = τ^α ∫ P_1 |z|^α`, and the integrand is integrable. -/
theorem integral_poissonKernel_mul_rpow {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) {τ : ℝ}
    (hτ : 0 < τ) :
    Integrable (fun z : E => halfSpacePoissonKernel E τ z * ‖z‖ ^ α) ∧
      ∫ z : E, halfSpacePoissonKernel E τ z * ‖z‖ ^ α =
        τ ^ α * ∫ z : E, halfSpacePoissonKernel E 1 z * ‖z‖ ^ α := by
  have hF := integrable_poissonKernel_one_mul_rpow (N := N) hα0 hα1
  have hrw : (fun z : E => halfSpacePoissonKernel E τ z * ‖z‖ ^ α) =
      fun z => ((τ ^ N)⁻¹ * τ ^ α) *
        (halfSpacePoissonKernel E 1 (τ⁻¹ • z) * ‖τ⁻¹ • z‖ ^ α) := by
    funext z
    rw [poissonKernel_scale hτ, norm_smul, Real.norm_of_nonneg (by positivity),
      Real.mul_rpow (by positivity) (norm_nonneg _), Real.inv_rpow hτ.le]
    field_simp
  rw [hrw]
  refine ⟨(hF.comp_smul (inv_ne_zero hτ.ne')).const_mul _, ?_⟩
  rw [integral_const_mul, Measure.integral_comp_inv_smul_of_nonneg volume
    (fun z : E => halfSpacePoissonKernel E 1 z * ‖z‖ ^ α) hτ.le, finrank_euclideanSpace,
    Fintype.card_fin, smul_eq_mul]
  field_simp

/-- `∫ |∇P_τ| |z|^α = τ^{α−1} ∫ |∇P_1| |z|^α`, and the integrand is integrable. -/
theorem integral_norm_gradP_mul_rpow {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) {τ : ℝ} (hτ : 0 < τ) :
    Integrable (fun z : E => ‖gradP τ z‖ * ‖z‖ ^ α) ∧
      ∫ z : E, ‖gradP τ z‖ * ‖z‖ ^ α = τ ^ (α - 1) * ∫ z : E, ‖gradP 1 z‖ * ‖z‖ ^ α := by
  have hF := integrable_norm_gradP_one_mul_rpow (N := N) hα0 hα1
  have hrw : (fun z : E => ‖gradP τ z‖ * ‖z‖ ^ α) =
      fun z => ((τ ^ (N + 1))⁻¹ * τ ^ α) * (‖gradP 1 (τ⁻¹ • z)‖ * ‖τ⁻¹ • z‖ ^ α) := by
    funext z
    rw [gradP_scale hτ, norm_smul, norm_smul (τ⁻¹), Real.norm_of_nonneg (by positivity),
      Real.norm_of_nonneg (by positivity), Real.mul_rpow (by positivity) (norm_nonneg _),
      Real.inv_rpow hτ.le]
    field_simp
  rw [hrw]
  refine ⟨(hF.comp_smul (inv_ne_zero hτ.ne')).const_mul _, ?_⟩
  rw [integral_const_mul, Measure.integral_comp_inv_smul_of_nonneg volume
    (fun z : E => ‖gradP 1 z‖ * ‖z‖ ^ α) hτ.le, finrank_euclideanSpace,
    Fintype.card_fin, smul_eq_mul, Real.rpow_sub hτ, Real.rpow_one]
  field_simp
  ring

end CaffarelliVasseur2010
