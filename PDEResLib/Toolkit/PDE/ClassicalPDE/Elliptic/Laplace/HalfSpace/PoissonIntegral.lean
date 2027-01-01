import PDEResLib.Toolkit.PDE.ClassicalPDE.Elliptic.Laplace.HalfSpace.PoissonKernel
import PDEResLib.Toolkit.PDE.ClassicalPDE.Elliptic.Laplace.HalfSpace.Reflection
import PDEResLib.Toolkit.PDE.ClassicalPDE.Elliptic.Laplace.Green.Ball
import PDEResLib.Toolkit.MeasureTheory.Convolution.ApproximateIdentity
import PDEResLib.Toolkit.MeasureTheory.Convolution.PointwiseApproximateIdentity

/-!
# The Poisson integral of the half-space

Let `E` be a finite-dimensional real inner product space of dimension `n`, with Lebesgue
measure, `Δ` Mathlib's Laplacian, and `P_z` the Poisson kernel of the upper half-space
`E × (0, ∞) ⊆ E ⊕ ℝ = WithLp 2 (E × ℝ)` (`HalfSpace/PoissonKernel.lean`). The **Poisson integral**
(harmonic extension) of boundary data `g : E → ℝ` is (Evans §2.2.4)

  `u(x, z) = (P_z ∗ g)(x) = ∫_E P_z(x − y) g(y) dy`  for `z > 0`,

set to `0` for `z ≤ 0`. In Evans' notation
`P_z(x − y) = K((x, z), y) = c_n z ‖(x, z) − (y, 0)‖^{−(n+1)}`.

## Main definitions

* `PDEResLib.Laplace.poissonExtension g`: the Poisson integral `u`.
* `PDEResLib.Laplace.poissonSolution g`: `u` in the open half-space, `g` on the hyperplane.

## Main results

Bounded data (Evans §2.2.4, Theorem 14):

* `laplacian_halfSpacePoissonKernel`: `(x, z) ↦ P_z(x − y)` is harmonic off its pole `(y, 0)`;
* `continuousOn_poissonExtension`, `harmonic_poissonExtension_of_abs_le`: the Poisson integral of
  bounded measurable data is `C^∞` and harmonic in the half-space;
* `tendsto_poissonExtension_boundary`: `u(p) → g(x₀)` as `p → (x₀, 0)` at continuity points of
  `g`; `continuousOn_poissonSolution`: `poissonSolution g` is continuous on `{z ≥ 0}`;
* `eq_poissonExtension_of_bounded`: **representation** of bounded harmonic functions continuous
  up to the boundary (half-space Liouville theorem);
* `integral_halfSpacePoissonKernel_mul_halfSpacePoissonKernel`, `halfSpacePoissonKernel_conv`:
  the **semigroup law** `P_z ∗ P_w = P_{z+w}`;
* `abs_poissonExtension_le_of_support_subset`: decay `|u(p)| ≤ c_n 2^{n+1} ‖p‖^{−n} ∫|g|` for `g`
  supported in a ball.

`Lᵠ` data, `1 ≤ q ≤ ∞`:

* `abs_poissonExtension_le`: `|u(x, z)| ≤ ‖P_z‖_{q'} ‖g‖_q`;
* `poissonExtension_add`: `u(·, b + a) = P_b ∗ u(·, a)`;
* `harmonicOnNhd_poissonExtension`: `u` is harmonic in the open half-space;
* `eLpNorm_poissonExtension_le`: `‖u(·, z)‖_q ≤ ‖g‖_q`;
* `tendsto_poissonExtension`: `u(·, z) → g` in `Lᵠ` as `z → 0⁺` (`q < ∞`);
* `poissonExtension_le_of_ae_le`: maximum principle, `g ≤ M` a.e. implies `u ≤ M`.

Elementary properties: `poissonExtension_congr_ae`, linearity (`poissonExtension_neg`,
`poissonExtension_const_mul`, `poissonExtension_sub`, `poissonExtension_affine`), order
(`poissonExtension_nonneg`, `poissonExtension_mono`), translation and dilation covariance
(`poissonExtension_comp_add_right`, `poissonExtension_comp_smul`) and joint measurability in a
parameter (`measurable_poissonExtension_uncurry`).

## Implementation notes

* Harmonicity for bounded data: `(x, z) ↦ P_z(x − y)` has the mean value property on spheres in
  the half-space, which passes to `u` by Fubini; `PDEResLib.Laplace.harmonic_of_sphere_mean_value`
  concludes. For `Lᵠ` data, `u(·, a)` is bounded (Hölder) and `u(·, a + b) = P_b ∗ u(·, a)`, so
  near any point `u` is a vertical translate of the Poisson integral of bounded data.
* The representation theorem compares `u` with the Poisson integral of its boundary values: the
  difference is bounded, harmonic, continuous up to the hyperplane and vanishes there, hence
  vanishes (`eq_zero_of_bounded_harmonic_upperHalfSpace`). The semigroup law follows by applying
  it to `(x, z) ↦ P_{z+b}(x − w)`.
* `Lᵠ` bounds: Minkowski's integral inequality and the continuity of translations in `Lᵠ`.
-/

open MeasureTheory Measure Set Filter Metric Module Topology InnerProductSpace
open scoped RealInnerProductSpace ENNReal Laplacian ContDiff

noncomputable section

namespace PDEResLib.Laplace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

local notation "𝔼" => WithLp 2 (E × ℝ)

/-! ### The kernel as a function on the half-space -/

/-- `P_{p.snd}(p.fst − y) = c_n p.snd ‖p − (y, 0)‖^{−(n+1)}` (Evans' form of the kernel). -/
theorem halfSpacePoissonKernel_eq_inv_norm_pow (p : 𝔼) (y : E) :
    halfSpacePoissonKernel E p.snd (p.fst - y) = halfSpacePoissonConst (finrank ℝ E) * p.snd *
      (‖p - WithLp.toLp 2 (y, 0)‖ ^ (finrank ℝ E + 1))⁻¹ := by
  have h : √(‖p.fst - y‖ ^ 2 + p.snd ^ 2) = ‖p - WithLp.toLp 2 (y, 0)‖ := by
    rw [← Real.sqrt_sq (norm_nonneg (p - WithLp.toLp 2 (y, 0))), WithLp.prod_norm_sq_eq_of_L2]
    simp [Real.norm_eq_abs, sq_abs]
  rw [halfSpacePoissonKernel_eq_div_sqrt_pow, h, div_eq_mul_inv]

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
/-- If `p ∈ upperHalfSpace E`, then `p` differs from `WithLp.toLp 2 (y, 0)`. -/
private theorem ne_toLp_of_mem {p : 𝔼} (hp : p ∈ upperHalfSpace E) (y : E) :
    p ≠ WithLp.toLp 2 (y, 0) := fun h ↦ by
  have : p.snd = 0 := by rw [h]; rfl
  exact (ne_of_gt (mem_upperHalfSpace.mp hp)) this

/-- If `p ≠ b`, then `(fun q : 𝔼 ↦ (‖q - b‖ ^ k)⁻¹)` is twice continuously differentiable at `p`.
-/
private theorem contDiffAt_inv_pow_norm_sub {p b : 𝔼} (hp : p ≠ b) (k : ℕ) :
    ContDiffAt ℝ 2 (fun q : 𝔼 ↦ (‖q - b‖ ^ k)⁻¹) p := by
  have hn : ContDiffAt ℝ 2 (fun q : 𝔼 ↦ ‖q - b‖) p :=
    (contDiffAt_norm ℝ (sub_ne_zero.mpr hp)).comp p (contDiffAt_id.sub contDiffAt_const)
  exact (hn.pow k).inv (pow_ne_zero k (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hp)))

/-- `(x, z) ↦ P_z(x − y)` is `C²` off its pole `(y, 0)`. -/
theorem contDiffAt_halfSpacePoissonKernel (y : E) {p : 𝔼} (hp : p ≠ WithLp.toLp 2 (y, 0)) :
    ContDiffAt ℝ 2 (fun q : 𝔼 ↦ halfSpacePoissonKernel E q.snd (q.fst - y)) p := by
  simp_rw [halfSpacePoissonKernel_eq_inv_norm_pow]
  exact ((contDiff_const.mul (WithLp.sndL 2 ℝ E ℝ).contDiff).contDiffAt).mul
    (contDiffAt_inv_pow_norm_sub hp _)

/-- `(x, z) ↦ P_z(x − y)` is `C²` on the open half-space. -/
theorem contDiffOn_halfSpacePoissonKernel (y : E) :
    ContDiffOn ℝ 2 (fun q : 𝔼 ↦ halfSpacePoissonKernel E q.snd (q.fst - y)) (upperHalfSpace E) :=
  fun _ hp ↦ (contDiffAt_halfSpacePoissonKernel y (ne_toLp_of_mem hp y)).contDiffWithinAt

/-! ### A uniform integrable majorant -/

omit [InnerProductSpace ℝ E] in
/-- Lower bound for the denominator, uniform over `p` with `p.snd ≥ δ`, `‖p.fst‖ ≤ A`. -/
private theorem denom_ge {δ A : ℝ} (hδ : 0 < δ) {p : 𝔼} (hp : δ ≤ p.snd) (hpA : ‖p.fst‖ ≤ A)
    (y : E) :
    min (1 / 4) (δ ^ 2 / (4 * (1 + A ^ 2))) * (1 + ‖y‖) ^ 2 ≤ ‖p.fst - y‖ ^ 2 + p.snd ^ 2 := by
  set κ := min (1 / 4 : ℝ) (δ ^ 2 / (4 * (1 + A ^ 2)))
  have hκ1 : κ ≤ 1 / 4 := min_le_left _ _
  have hκ2 : κ * (4 * (1 + A ^ 2)) ≤ δ ^ 2 := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
  have hκ0 : 0 ≤ κ := le_min (by norm_num) (by positivity)
  have hy : 1 + ‖y‖ ≤ (1 + A) + ‖p.fst - y‖ := by
    linarith [norm_le_norm_add_norm_sub p.fst y]
  calc κ * (1 + ‖y‖) ^ 2 ≤ κ * ((1 + A) + ‖p.fst - y‖) ^ 2 := by gcongr
    _ ≤ κ * (4 * (1 + A ^ 2) + 4 * ‖p.fst - y‖ ^ 2) := by
        gcongr
        linarith [sq_nonneg (1 + A - ‖p.fst - y‖), sq_nonneg (1 - A), sq_nonneg ‖p.fst - y‖]
    _ ≤ ‖p.fst - y‖ ^ 2 + δ ^ 2 := by nlinarith [sq_nonneg ‖p.fst - y‖]
    _ ≤ ‖p.fst - y‖ ^ 2 + p.snd ^ 2 := by gcongr

/-- **Uniform majorant**: for `δ ≤ p.snd ≤ M` and `‖p.fst‖ ≤ A`,
`P_{p.snd}(p.fst − y) ≤ C_{δ,A,M} (1 + ‖y‖)^{−(n+1)}`. -/
theorem halfSpacePoissonKernel_le_bound {δ A M : ℝ} (hδ : 0 < δ) {p : 𝔼} (hp : δ ≤ p.snd)
    (hpM : p.snd ≤ M) (hpA : ‖p.fst‖ ≤ A) (y : E) :
    halfSpacePoissonKernel E p.snd (p.fst - y) ≤
      halfSpacePoissonConst (finrank ℝ E) * M /
          (min (1 / 4) (δ ^ 2 / (4 * (1 + A ^ 2)))) ^ ((finrank ℝ E + 1 : ℝ) / 2) *
        (1 + ‖y‖) ^ (-((finrank ℝ E : ℝ) + 1)) := by
  have hD := denom_ge hδ hp hpA y
  set κ := min (1 / 4 : ℝ) (δ ^ 2 / (4 * (1 + A ^ 2)))
  have hκ0 : 0 < κ := lt_min (by norm_num) (by positivity)
  have hc := halfSpacePoissonConst_pos (finrank ℝ E)
  have hM : 0 < M := by linarith
  have hs : ((1 + ‖y‖) ^ 2) ^ ((finrank ℝ E + 1 : ℝ) / 2) = (1 + ‖y‖) ^ (finrank ℝ E + 1 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    congr 1
    push_cast
    ring
  calc halfSpacePoissonKernel E p.snd (p.fst - y)
      ≤ halfSpacePoissonConst (finrank ℝ E) * M /
          (κ * (1 + ‖y‖) ^ 2) ^ ((finrank ℝ E + 1 : ℝ) / 2) := by
        rw [halfSpacePoissonKernel]
        gcongr
    _ = _ := by
        rw [Real.mul_rpow hκ0.le (sq_nonneg _), hs, Real.rpow_neg (by positivity)]
        field_simp

omit [InnerProductSpace ℝ E] in
/-- Heights and horizontal norms on a closed ball. -/
private theorem mem_closedBall_bounds {p₀ p : 𝔼} {r : ℝ} (hp : p ∈ closedBall p₀ r) :
    p₀.snd - r ≤ p.snd ∧ p.snd ≤ p₀.snd + r ∧ ‖p.fst‖ ≤ ‖p₀.fst‖ + r := by
  rw [mem_closedBall, dist_eq_norm] at hp
  have h1 := WithLp.norm_snd_le (x := p - p₀)
  rw [WithLp.sub_snd, Real.norm_eq_abs] at h1
  have h2 := WithLp.norm_fst_le (x := p - p₀)
  rw [WithLp.sub_fst] at h2
  have h3 := norm_sub_norm_le p.fst p₀.fst
  have h4 := abs_le.mp (h1.trans hp)
  exact ⟨by linarith [h4.1], by linarith [h4.2], by linarith⟩

omit [InnerProductSpace ℝ E] in
/-- A closed ball inside the open half-space stays at positive height `p₀.snd − r > 0`. -/
private theorem snd_sub_pos_of_closedBall_subset [NormedSpace ℝ E] {p₀ : 𝔼} {r : ℝ} (hr : 0 < r)
    (hB : closedBall p₀ r ⊆ upperHalfSpace E) : 0 < p₀.snd - r := by
  have hmem : p₀ - r • halfSpaceNormal E ∈ closedBall p₀ r := by
    rw [mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
      norm_halfSpaceNormal, mul_one, Real.norm_eq_abs, abs_of_pos hr]
  have := mem_upperHalfSpace.mp (hB hmem)
  rwa [WithLp.sub_snd, WithLp.smul_snd, halfSpaceNormal_snd, smul_eq_mul, mul_one] at this

variable [FiniteDimensional ℝ E]

/-- **The kernel is harmonic**: `Δ_{(x, z)} P_z(x − y) = 0` off the pole `(y, 0)`. -/
theorem laplacian_halfSpacePoissonKernel (y : E) {p : 𝔼} (hp : p ≠ WithLp.toLp 2 (y, 0)) :
    Δ (fun q : 𝔼 ↦ halfSpacePoissonKernel E q.snd (q.fst - y)) p = 0 := by
  let _ : MeasurableSpace 𝔼 := borel 𝔼
  have : BorelSpace 𝔼 := ⟨rfl⟩
  set b : 𝔼 := WithLp.toLp 2 (y, 0)
  have hpb : p - b ≠ 0 := sub_ne_zero.2 hp
  have : Nontrivial 𝔼 := ⟨⟨p, b, hp⟩⟩
  have hσ := measureReal_sphere_pos (0 : 𝔼) one_pos
  rw [finrank_withLp_prod] at hσ
  set σ := (μHE[finrank ℝ E + 1 - 1] : Measure 𝔼).real (sphere 0 1)
  have hK : (fun q : 𝔼 ↦ halfSpacePoissonKernel E q.snd (q.fst - y)) =ᶠ[𝓝 p] fun q ↦
      ((-(halfSpacePoissonConst (finrank ℝ E) * σ)) •
        fun w : 𝔼 ↦ fderiv ℝ fundamentalSolution w (halfSpaceNormal E)) (q + -b) := by
    filter_upwards [isOpen_ne.mem_nhds hp] with q hq
    have hq' : 0 < ‖q - b‖ := norm_pos_iff.2 (sub_ne_zero.2 hq)
    have hsnd : (q - b).snd = q.snd := by simp [b]
    rw [halfSpacePoissonKernel_eq_inv_norm_pow, show WithLp.toLp 2 (y, 0) = b from rfl,
      Pi.smul_apply, ← sub_eq_add_neg,
      ← inner_gradient_left, (hasGradientAt_fundamentalSolution (sub_ne_zero.2 hq)).gradient,
      real_inner_smul_left, real_inner_comm, inner_halfSpaceNormal, finrank_withLp_prod, hsnd,
      smul_eq_mul]
    field_simp
    exact (mul_div_cancel_right₀ _ hσ.ne').symm
  rw [(laplacian_congr_nhds hK).eq_of_nhds, laplacian_comp_add_right, ← sub_eq_add_neg,
    laplacian_smul _ (((contDiffAt_fundamentalSolution hpb).fderiv_right (by simp)).clm_apply
      contDiffAt_const), laplacian_fderiv_fundamentalSolution hpb, smul_zero]

variable [MeasurableSpace E] [BorelSpace E]

/-! ### The Poisson integral -/

/-- The **Poisson integral** (harmonic extension) `u(x, z) = (P_z ∗ g)(x) = ∫ P_z(x − y) g(y) dy`
of `g : E → ℝ` to the upper half-space, set to `0` for `z ≤ 0`. -/
def poissonExtension (θ : E → ℝ) (p : WithLp 2 (E × ℝ)) : ℝ :=
  if 0 < (WithLp.ofLp p).2 then
    ∫ y, halfSpacePoissonKernel E (WithLp.ofLp p).2 ((WithLp.ofLp p).1 - y) * θ y
  else 0

/-- `u(x, z) = ∫ P_z(x − y) g(y) dy` for `z > 0`. -/
theorem poissonExtension_toLp {z : ℝ} (hz : 0 < z) (θ : E → ℝ) (x : E) :
    poissonExtension θ (WithLp.toLp 2 (x, z)) = ∫ y, halfSpacePoissonKernel E z (x - y) * θ y := by
  rw [poissonExtension, ite_eq_left hz]

/-- `u(x, z) = ∫ P_z(y) g(x − y) dy` for `z > 0`. -/
theorem poissonExtension_toLp' {z : ℝ} (hz : 0 < z) (θ : E → ℝ) (x : E) :
    poissonExtension θ (WithLp.toLp 2 (x, z)) = ∫ y, halfSpacePoissonKernel E z y * θ (x - y) := by
  rw [poissonExtension_toLp hz, ← integral_sub_left_eq_self _ volume x]
  simp only [sub_sub_cancel]

/-- `u(p) = ∫ P_{p.snd}(p.fst − y) g(y) dy` in the open half-space. -/
theorem poissonExtension_of_mem {θ : E → ℝ} {p : 𝔼} (hp : p ∈ upperHalfSpace E) :
    poissonExtension θ p = ∫ y, halfSpacePoissonKernel E p.snd (p.fst - y) * θ y :=
  ite_eq_left hp

/-- `u = 0` off the open half-space. -/
theorem poissonExtension_of_nonpos (θ : E → ℝ) {p : WithLp 2 (E × ℝ)}
    (hp : (WithLp.ofLp p).2 ≤ 0) : poissonExtension θ p = 0 := by
  rw [poissonExtension, ite_eq_right (not_lt.2 hp)]

/-- The majorant `(1 + ‖y‖)^{−(n+1)}` is integrable on `E`. -/
private theorem integrable_one_add_norm_rpow_neg :
    Integrable (fun y : E ↦ (1 + ‖y‖) ^ (-((finrank ℝ E : ℝ) + 1))) volume :=
  integrable_one_add_norm (by linarith)

/-- On a closed ball in the open half-space the kernels `P_{p.snd}(p.fst − ·)` have a common
integrable majorant. -/
private theorem exists_integrable_kernel_le {p₀ : 𝔼} {r : ℝ} (hr : 0 < r)
    (hB : closedBall p₀ r ⊆ upperHalfSpace E) : ∃ B : E → ℝ, Integrable B ∧
      ∀ p ∈ closedBall p₀ r, ∀ y, halfSpacePoissonKernel E p.snd (p.fst - y) ≤ B y :=
  ⟨_, integrable_one_add_norm_rpow_neg.const_mul _, fun _ hp ↦
    have h := mem_closedBall_bounds hp
    halfSpacePoissonKernel_le_bound (snd_sub_pos_of_closedBall_subset hr hB) h.1 h.2.1 h.2.2⟩

/-- `(p, y) ↦ P_{p.snd}(p.fst − y)` is measurable. -/
private theorem measurable_kernel_pair :
    Measurable fun w : 𝔼 × E ↦ halfSpacePoissonKernel E w.1.snd (w.1.fst - w.2) := by
  have harg : Continuous (fun w : 𝔼 × E ↦ (w.1.snd, w.1.fst - w.2)) :=
    ((WithLp.sndL 2 ℝ E ℝ).continuous.comp continuous_fst).prodMk
      (((WithLp.fstL 2 ℝ E ℝ).continuous.comp continuous_fst).sub continuous_snd)
  have h := (measurable_halfSpacePoissonKernel_uncurry (E := E)).comp harg.measurable
  simpa only [Function.comp_def, Function.uncurry] using h

/-! ### Bounded data: continuity, mean value property, harmonicity -/

/-- For bounded measurable `g` and `z > 0`, `P_z(x − ·) g` is integrable. -/
theorem integrable_halfSpacePoissonKernel_sub_mul_of_abs_le {g : E → ℝ}
    (hg : AEStronglyMeasurable g volume) {C : ℝ} (hC : ∀ y, |g y| ≤ C) {z : ℝ} (hz : 0 < z)
    (x : E) : Integrable (fun y ↦ halfSpacePoissonKernel E z (x - y) * g y) :=
  ((integrable_halfSpacePoissonKernel hz).comp_sub_left x).mul_bdd hg
    (Eventually.of_forall fun y ↦ by rw [Real.norm_eq_abs]; exact hC y)

/-- `|u| ≤ sup |g|` for bounded measurable `g`. -/
theorem abs_poissonExtension_le_of_abs_le {g : E → ℝ} (hg : AEStronglyMeasurable g volume)
    {C : ℝ} (hC : ∀ y, |g y| ≤ C) (p : 𝔼) : |poissonExtension g p| ≤ C := by
  have _ := hg
  by_cases hp : p ∈ upperHalfSpace E
  · have hz : 0 < p.snd := hp
    have hK := (integrable_halfSpacePoissonKernel hz).comp_sub_left p.fst
    rw [poissonExtension_of_mem hp, ← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le (hK.mul_const C) (.of_forall fun y ↦ ?_)).trans_eq ?_
    · rw [norm_mul, Real.norm_of_nonneg (halfSpacePoissonKernel_nonneg hz.le _)]
      exact mul_le_mul_of_nonneg_left (hC y) (halfSpacePoissonKernel_nonneg hz.le _)
    · rw [integral_mul_const, integral_sub_left_eq_self (halfSpacePoissonKernel E p.snd)
        volume p.fst, integral_halfSpacePoissonKernel hz, one_mul]
  · rw [poissonExtension_of_nonpos g (not_lt.mp hp), abs_zero]
    exact (abs_nonneg _).trans (hC 0)

/-- **Continuity of the Poisson integral** of bounded measurable data in the open half-space. -/
theorem continuousOn_poissonExtension {g : E → ℝ} (hg : AEStronglyMeasurable g volume) {C : ℝ}
    (hC : ∀ y, |g y| ≤ C) : ContinuousOn (poissonExtension g) (upperHalfSpace E) := by
  intro p₀ hp₀
  obtain ⟨r, hr, hB⟩ := nhds_basis_closedBall.mem_iff.1 (isOpen_upperHalfSpace.mem_nhds hp₀)
  obtain ⟨B, hBi, hKB⟩ := exists_integrable_kernel_le hr hB
  have hev : poissonExtension g =ᶠ[𝓝 p₀]
      fun p ↦ ∫ y, halfSpacePoissonKernel E p.snd (p.fst - y) * g y := by
    filter_upwards [isOpen_upperHalfSpace.mem_nhds hp₀] with p hp using poissonExtension_of_mem hp
  refine (ContinuousAt.congr ?_ hev.symm).continuousWithinAt
  refine continuousAt_of_dominated (bound := fun y ↦ B y * C) ?_ ?_ (hBi.mul_const C)
    (.of_forall fun y ↦ (contDiffAt_halfSpacePoissonKernel y
      (ne_toLp_of_mem hp₀ y)).continuousAt.mul continuousAt_const)
  · filter_upwards [isOpen_upperHalfSpace.mem_nhds hp₀] with p hp
    exact ((continuous_halfSpacePoissonKernel hp).comp
      (continuous_sub_left p.fst)).aestronglyMeasurable.mul hg
  · filter_upwards [closedBall_mem_nhds p₀ hr] with p hp
    refine .of_forall fun y ↦ ?_
    have hK0 : 0 ≤ halfSpacePoissonKernel E p.snd (p.fst - y) :=
      halfSpacePoissonKernel_nonneg (hB hp).le _
    rw [norm_mul, Real.norm_of_nonneg hK0]
    exact mul_le_mul (hKB p hp y) (hC y) (abs_nonneg _) (hK0.trans (hKB p hp y))

/-- **Spherical mean value property of the Poisson integral** of bounded measurable data on every
closed ball in the open half-space. -/
theorem sphere_mean_value_poissonExtension {g : E → ℝ} (hg : AEStronglyMeasurable g volume)
    {C : ℝ} (hC : ∀ y, |g y| ≤ C) {p₀ : 𝔼} {r : ℝ} (hr : 0 < r)
    (hB : closedBall p₀ r ⊆ upperHalfSpace E) :
    poissonExtension g p₀ = ⨍ p in sphere p₀ r, poissonExtension g p ∂μHE[finrank ℝ 𝔼 - 1] := by
  obtain ⟨B, hBi, hKB⟩ := exists_integrable_kernel_le hr hB
  have hS : sphere p₀ r ⊆ closedBall p₀ r := sphere_subset_closedBall
  have hmS : MeasurableSet (sphere p₀ r) := isClosed_sphere.measurableSet
  have : IsFiniteMeasure ((μHE[finrank ℝ 𝔼 - 1] : Measure 𝔼).restrict (sphere p₀ r)) :=
    isFiniteMeasure_restrict_sphere p₀ hr
  -- Fubini for `(p, y) ↦ P_{p.snd}(p.fst − y) g(y)`
  have hF : Integrable (fun w : 𝔼 × E ↦ halfSpacePoissonKernel E w.1.snd (w.1.fst - w.2) * g w.2)
      (((μHE[finrank ℝ 𝔼 - 1] : Measure 𝔼).restrict (sphere p₀ r)).prod volume) := by
    refine ((hBi.mul_const C).comp_snd _).mono' (measurable_kernel_pair.aestronglyMeasurable.mul
      (hg.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)) ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem hmS)] with w hw
    have hK0 : 0 ≤ halfSpacePoissonKernel E w.1.snd (w.1.fst - w.2) :=
      halfSpacePoissonKernel_nonneg (hB (hS hw)).le _
    have hKw := hKB _ (hS hw) w.2
    rw [norm_mul, Real.norm_of_nonneg hK0]
    exact mul_le_mul hKw (hC _) (abs_nonneg _) (hK0.trans hKw)
  rw [setAverage_eq, setIntegral_congr_fun hmS fun p hp ↦ poissonExtension_of_mem (hB (hS hp)),
    integral_integral_swap hF, ← integral_smul,
    poissonExtension_of_mem (hB (mem_closedBall_self hr.le))]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  simp only [integral_mul_const]
  rw [mean_value_sphere isOpen_upperHalfSpace hB (contDiffOn_halfSpacePoissonKernel y)
    (fun p hp ↦ laplacian_halfSpacePoissonKernel y (ne_toLp_of_mem hp y)) hr, setAverage_eq,
    smul_eq_mul, smul_eq_mul, mul_assoc]

/-- **The Poisson integral of bounded measurable data is `C^∞` and harmonic** in the open
half-space. -/
theorem harmonic_poissonExtension_of_abs_le {g : E → ℝ} (hg : AEStronglyMeasurable g volume)
    {C : ℝ} (hC : ∀ y, |g y| ≤ C) :
    ContDiffOn ℝ ∞ (poissonExtension g) (upperHalfSpace E) ∧
      ∀ p ∈ upperHalfSpace E, Δ (poissonExtension g) p = 0 :=
  harmonic_of_sphere_mean_value isOpen_upperHalfSpace (continuousOn_poissonExtension hg hC)
    fun _ _ _ hr hB ↦ sphere_mean_value_poissonExtension hg hC hr hB

/-! ### Boundary behaviour -/

/-- **Boundary values of the Poisson integral**: at a continuity point `x₀` of the bounded
measurable `g`, `u(p) → g(x₀)` as `p → (x₀, 0)` inside the half-space. -/
theorem tendsto_poissonExtension_boundary {g : E → ℝ} (hg : AEStronglyMeasurable g volume)
    {C : ℝ} (hC : ∀ y, |g y| ≤ C) {x₀ : E} (hgc : ContinuousAt g x₀) :
    Tendsto (poissonExtension g) (𝓝[upperHalfSpace E] (WithLp.toLp 2 (x₀, 0))) (𝓝 (g x₀)) := by
  set l := 𝓝[upperHalfSpace E] (WithLp.toLp 2 (x₀, (0 : ℝ)))
  have hl : ∀ᶠ p in l, 0 < p.snd := eventually_mem_nhdsWithin
  have hfst : Tendsto (fun p : WithLp 2 (E × ℝ) ↦ p.fst) l (𝓝 x₀) :=
    ((WithLp.fstL 2 ℝ E ℝ).continuous.tendsto _).mono_left nhdsWithin_le_nhds
  have hsnd : Tendsto (fun p : WithLp 2 (E × ℝ) ↦ p.snd) l (𝓝 0) :=
    ((WithLp.sndL 2 ℝ E ℝ).continuous.tendsto _).mono_left nhdsWithin_le_nhds
  suffices key : Tendsto (fun p : WithLp 2 (E × ℝ) ↦
      ∫ y, halfSpacePoissonKernel E p.snd (p.fst - y) • g y) l (𝓝 (g x₀)) from
    key.congr' (hl.mono fun p hp ↦ (poissonExtension_of_mem hp).symm)
  refine tendsto_integral_smul_of_tendsto_mass (F := 𝓝 x₀) (μ := volume)
    (k := fun (p : WithLp 2 (E × ℝ)) y ↦ halfSpacePoissonKernel E p.snd (p.fst - y))
    (hl.mono fun p hp ↦ .of_forall fun y ↦ halfSpacePoissonKernel_nonneg hp.le _)
    (hl.mono fun p hp ↦ (integrable_halfSpacePoissonKernel hp).comp_sub_left p.fst)
    (tendsto_const_nhds.congr' (hl.mono fun p hp ↦ ?_)) (fun U hU ↦ ?_) hg (.of_forall hC)
    hgc
  · beta_reduce
    rw [integral_sub_left_eq_self (halfSpacePoissonKernel E p.snd) volume p.fst,
      integral_halfSpacePoissonKernel hp]
  · obtain ⟨δ, hδ, hU⟩ := Metric.mem_nhds_iff.1 hU
    refine ⟨_, hU, measurableSet_ball, ?_⟩
    obtain ⟨B, hB, hPB⟩ := exists_halfSpacePoissonKernel_le_mul_of_le_norm (E := E) (half_pos hδ)
    refine squeeze_zero' (hl.mono fun p hp ↦ integral_nonneg fun y ↦
      halfSpacePoissonKernel_nonneg hp.le _) ?_
      (by simpa using hsnd.mul_const (∫ y, |B y|))
    filter_upwards [hl, hfst (Metric.ball_mem_nhds x₀ (half_pos hδ))] with p hp hpx
    calc ∫ y in (Metric.ball x₀ δ)ᶜ, halfSpacePoissonKernel E p.snd (p.fst - y)
        ≤ ∫ y in (Metric.ball x₀ δ)ᶜ, p.snd * |B (p.fst - y)| := by
          refine setIntegral_mono_on
            ((integrable_halfSpacePoissonKernel hp).comp_sub_left p.fst).integrableOn
            ((hB.abs.comp_sub_left p.fst).const_mul _).integrableOn measurableSet_ball.compl
            fun y hy ↦ (hPB _ hp _ ?_).trans (by gcongr; exact le_abs_self _)
          have h1 : δ ≤ dist y x₀ := by simpa using hy
          have h2 : dist p.fst x₀ < δ / 2 := hpx
          rw [← dist_eq_norm]
          linarith [dist_triangle_left y x₀ p.fst]
      _ ≤ ∫ y, p.snd * |B (p.fst - y)| := setIntegral_le_integral
          ((hB.abs.comp_sub_left p.fst).const_mul _) (.of_forall fun y ↦ by positivity)
      _ = p.snd * ∫ y, |B y| := by
          rw [integral_const_mul, integral_sub_left_eq_self (fun y ↦ |B y|) volume p.fst]

/-! ### The Dirichlet problem on the half-space -/

/-- The solution of the Dirichlet problem on the half-space with boundary data `g`: the Poisson
integral of `g` in the open half-space, `g` itself on and below the hyperplane. -/
def poissonSolution (g : E → ℝ) (p : WithLp 2 (E × ℝ)) : ℝ :=
  if 0 < p.snd then poissonExtension g p else g p.fst

/-- If `p ∈ upperHalfSpace E`, then `poissonSolution g p` equals `poissonExtension g p`. -/
theorem poissonSolution_of_mem (g : E → ℝ) {p : 𝔼} (hp : p ∈ upperHalfSpace E) :
    poissonSolution g p = poissonExtension g p := ite_eq_left hp

/-- If `p.snd ≤ 0`, then `poissonSolution g p` equals `g p.fst`. -/
theorem poissonSolution_of_nonpos (g : E → ℝ) {p : 𝔼} (hp : p.snd ≤ 0) :
    poissonSolution g p = g p.fst := ite_eq_right (not_lt.mpr hp)

/-- The solution of the Dirichlet problem with bounded continuous data `g` is continuous on the
closed half-space. -/
theorem continuousOn_poissonSolution {g : E → ℝ} (hg : Continuous g) {C : ℝ}
    (hC : ∀ y, |g y| ≤ C) : ContinuousOn (poissonSolution g) {p : 𝔼 | 0 ≤ p.snd} := by
  intro p hp
  rcases (show (0 : ℝ) ≤ p.snd from hp).lt_or_eq with hpos | hzero
  · have hU := isOpen_upperHalfSpace.mem_nhds hpos
    refine (((continuousOn_poissonExtension hg.aestronglyMeasurable hC).continuousAt hU).congr
      ?_).continuousWithinAt
    filter_upwards [hU] with q hq using (poissonSolution_of_mem g hq).symm
  have hset : {p : 𝔼 | 0 ≤ p.snd} = upperHalfSpace E ∪ {p | p.snd = 0} := by
    ext q
    exact (le_iff_lt_or_eq (a := 0) (b := q.snd)).trans (or_congr_right eq_comm)
  rw [ContinuousWithinAt, poissonSolution_of_nonpos g hzero.ge, hset, nhdsWithin_union]
  refine Tendsto.sup ?_ ?_
  · have h := tendsto_poissonExtension_boundary hg.aestronglyMeasurable hC
      (hg.continuousAt (x := p.fst))
    rw [show WithLp.toLp 2 (p.fst, 0) = p by rw [hzero]; rfl] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with q hq using (poissonSolution_of_mem g hq).symm
  · refine (((hg.comp (WithLp.fstL 2 ℝ E ℝ).continuous).tendsto p).mono_left
      nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with q hq using
      (poissonSolution_of_nonpos g (le_of_eq hq)).symm

/-- The solution of the Dirichlet problem is bounded by `sup |g|`. -/
theorem abs_poissonSolution_le {g : E → ℝ} (hg : AEStronglyMeasurable g volume) {C : ℝ}
    (hC : ∀ y, |g y| ≤ C) (p : 𝔼) : |poissonSolution g p| ≤ C := by
  by_cases hp : p ∈ upperHalfSpace E
  · rw [poissonSolution_of_mem g hp]; exact abs_poissonExtension_le_of_abs_le hg hC p
  · rw [poissonSolution_of_nonpos g (not_lt.mp hp)]; exact hC _

/-- **Representation of bounded solutions of the half-space Dirichlet problem**: if `u` is
bounded, `C²` and harmonic in `{z > 0}`, continuous on `{z ≥ 0}` with boundary values `g`
(bounded, continuous), then `u` is the Poisson integral of `g` in the open half-space. -/
theorem eq_poissonExtension_of_bounded {u : 𝔼 → ℝ} (hu : ContDiffOn ℝ 2 u (upperHalfSpace E))
    (hharm : ∀ p ∈ upperHalfSpace E, Δ u p = 0) (hcont : ContinuousOn u {p | 0 ≤ p.snd})
    {g : E → ℝ} (hg : Continuous g) {C : ℝ} (hC : ∀ y, |g y| ≤ C)
    (hbdry : ∀ y : E, u (WithLp.toLp 2 (y, 0)) = g y) {M : ℝ}
    (hM : ∀ p : 𝔼, 0 ≤ p.snd → |u p| ≤ M) :
    ∀ p ∈ upperHalfSpace E, u p = poissonExtension g p := by
  set U : 𝔼 → ℝ := fun p ↦ u p - poissonSolution g p with hU
  have hP := harmonic_poissonExtension_of_abs_le hg.aestronglyMeasurable hC
  have hP2 : ContDiffOn ℝ 2 (poissonExtension g) (upperHalfSpace E) :=
    hP.1.of_le (WithTop.coe_le_coe.mpr le_top)
  have hU2 : ContDiffOn ℝ 2 U (upperHalfSpace E) :=
    hu.sub (hP2.congr fun p hp ↦ poissonSolution_of_mem g hp)
  have hUharm : ∀ p ∈ upperHalfSpace E, Δ U p = 0 := by
    intro p hp
    have hopen : upperHalfSpace E ∈ 𝓝 p := isOpen_upperHalfSpace.mem_nhds hp
    have heq : U =ᶠ[𝓝 p] fun q ↦ u q - poissonExtension g q := by
      filter_upwards [hopen] with q hq
      simp only [hU, poissonSolution_of_mem g hq]
    rw [(laplacian_congr_nhds heq).eq_of_nhds]
    change Δ (u - poissonExtension g) p = 0
    rw [(hu.contDiffAt hopen).laplacian_sub (hP2.contDiffAt hopen), hharm p hp, hP.2 p hp, sub_zero]
  have hUcont : ContinuousOn U {p : 𝔼 | 0 ≤ p.snd} :=
    hcont.sub (continuousOn_poissonSolution hg hC)
  have hUzero : ∀ p : 𝔼, p.snd = 0 → U p = 0 := by
    intro p hp
    have hpl : p = WithLp.toLp 2 (p.fst, 0) := by rw [← hp]; rfl
    have h1 : u p = g p.fst := by
      have := hbdry p.fst
      rwa [← hpl] at this
    simp only [hU, poissonSolution_of_nonpos g hp.le, h1, sub_self]
  have hUbdd : ∀ p : 𝔼, 0 ≤ p.snd → |U p| ≤ M + C := fun p hp ↦
    (abs_sub _ _).trans (add_le_add (hM p hp) (abs_poissonSolution_le hg.aestronglyMeasurable hC p))
  intro p hp
  have h := eq_zero_of_bounded_harmonic_upperHalfSpace hU2 hUharm hUcont hUzero hUbdd p
    (le_of_lt hp)
  simp only [hU, poissonSolution_of_mem g hp] at h
  linarith

/-! ### The semigroup law -/

/-- **Semigroup law** of the half-space Poisson kernel:
`∫ P_b(x − y) P_a(y − u) dy = P_{b+a}(x − u)` for `a, b > 0`. Proof (Dirichlet problem on the
half-space): `V(x, z) = P_{z+a}(x − u)` is bounded and harmonic in `{z > 0}`, continuous on
`{z ≥ 0}` with boundary values `P_a(· − u)`, hence is the Poisson integral of its boundary
values; evaluate at `(x, b)`. -/
theorem integral_halfSpacePoissonKernel_mul_halfSpacePoissonKernel {a b : ℝ} (ha : 0 < a)
    (hb : 0 < b) (x u : E) :
    ∫ y, halfSpacePoissonKernel E b (x - y) * halfSpacePoissonKernel E a (y - u) =
      halfSpacePoissonKernel E (b + a) (x - u) := by
  have hc := halfSpacePoissonConst_pos (finrank ℝ E)
  set k : 𝔼 → ℝ := fun q ↦ halfSpacePoissonKernel E q.snd (q.fst - u)
  set e : 𝔼 := a • halfSpaceNormal E
  have hke (q : 𝔼) : k (q + e) = halfSpacePoissonKernel E (q.snd + a) (q.fst - u) := by simp [k, e]
  have hne {q : 𝔼} (hq : 0 ≤ q.snd) : q + e ≠ WithLp.toLp 2 (u, 0) :=
    ne_toLp_of_mem (show 0 < (q + e).snd by simp [e]; linarith) u
  have hdiff {q : 𝔼} (hq : 0 ≤ q.snd) : ContDiffAt ℝ 2 (fun q ↦ k (q + e)) q :=
    ContDiffAt.comp q (g := k) (f := fun q ↦ q + e)
      (contDiffAt_halfSpacePoissonKernel u (hne hq)) (contDiffAt_id.add contDiffAt_const)
  have hbd {z : ℝ} (hz : a ≤ z) (y : E) :
      |halfSpacePoissonKernel E z y| ≤ halfSpacePoissonConst (finrank ℝ E) / a ^ finrank ℝ E := by
    rw [abs_of_nonneg (halfSpacePoissonKernel_nonneg (ha.le.trans hz) _)]
    exact (halfSpacePoissonKernel_le (ha.trans_le hz) _).trans (by gcongr)
  have h := eq_poissonExtension_of_bounded (u := fun q ↦ k (q + e))
    (fun q hq ↦ (hdiff (le_of_lt hq)).contDiffWithinAt)
    (fun q hq ↦ by
      rw [laplacian_comp_add_right]
      exact laplacian_halfSpacePoissonKernel u (hne (le_of_lt hq)))
    (fun q hq ↦ (hdiff hq).continuousAt.continuousWithinAt)
    ((continuous_halfSpacePoissonKernel ha).comp (continuous_sub_right u))
    (fun y ↦ hbd le_rfl _) (fun y ↦ by simp [hke])
    (fun q hq ↦ by rw [hke]; exact hbd (by linarith) _) (WithLp.toLp 2 (x, b)) hb
  rw [poissonExtension_toLp hb, hke] at h
  exact h.symm

/-- **Semigroup law**: `P_z ∗ P_w = P_{z+w}` for `z, w > 0`. -/
theorem halfSpacePoissonKernel_conv {z w : ℝ} (hz : 0 < z) (hw : 0 < w) (x : E) :
    ∫ y, halfSpacePoissonKernel E z (x - y) * halfSpacePoissonKernel E w y =
      halfSpacePoissonKernel E (z + w) x := by
  have h := integral_halfSpacePoissonKernel_mul_halfSpacePoissonKernel hw hz x 0
  simp only [sub_zero] at h
  exact h

/-! ### Decay for compactly supported data -/

/-- **Decay of the Poisson integral of compactly supported data**: if `g = 0` outside `B(0, R)`,
then `|u(p)| ≤ c_n 2^{n+1} ‖p‖^{−n} ∫ |g|` for `p` in the half-space with `‖p‖ ≥ 2R`. -/
theorem abs_poissonExtension_le_of_support_subset {g : E → ℝ} (hg : Integrable g volume)
    {R : ℝ} (hsupp : ∀ y, R < ‖y‖ → g y = 0) {p : 𝔼} (hp : p ∈ upperHalfSpace E)
    (hpR : 2 * R ≤ ‖p‖) :
    |poissonExtension g p| ≤
      halfSpacePoissonConst (finrank ℝ E) * 2 ^ (finrank ℝ E + 1) / ‖p‖ ^ finrank ℝ E *
        ∫ y, |g y| := by
  set n := finrank ℝ E
  have hc := halfSpacePoissonConst_pos n
  have hz : 0 < p.snd := hp
  have hps : p.snd ≤ ‖p‖ :=
    (le_abs_self _).trans (Real.norm_eq_abs p.snd ▸ WithLp.norm_snd_le (x := p))
  have hp0 : 0 < ‖p‖ := hz.trans_le hps
  have hpt : ∀ y, ‖halfSpacePoissonKernel E p.snd (p.fst - y) * g y‖
      ≤ halfSpacePoissonConst n * 2 ^ (n + 1) / ‖p‖ ^ n * |g y| := by
    intro y
    rw [Real.norm_eq_abs]
    by_cases hy : R < ‖y‖
    · rw [hsupp y hy]; simp
    · push Not at hy
      rw [abs_mul, abs_of_nonneg (halfSpacePoissonKernel_nonneg hz.le _)]
      apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
      have hnorm : ‖(WithLp.toLp 2 (y, (0 : ℝ)) : 𝔼)‖ = ‖y‖ := by simp
      have h1 : ‖p‖ / 2 ≤ ‖p - WithLp.toLp 2 (y, 0)‖ := by
        have := norm_sub_norm_le p (WithLp.toLp 2 (y, (0 : ℝ)))
        linarith
      rw [halfSpacePoissonKernel_eq_inv_norm_pow]
      have h2 : (‖p‖ / 2) ^ (n + 1) ≤ ‖p - WithLp.toLp 2 (y, 0)‖ ^ (n + 1) :=
        pow_le_pow_left₀ (by positivity) h1 _
      have h3 : 0 < (‖p‖ / 2) ^ (n + 1) := by positivity
      calc halfSpacePoissonConst n * p.snd * (‖p - WithLp.toLp 2 (y, 0)‖ ^ (n + 1))⁻¹
          ≤ halfSpacePoissonConst n * ‖p‖ * ((‖p‖ / 2) ^ (n + 1))⁻¹ :=
            mul_le_mul (mul_le_mul_of_nonneg_left hps hc.le) (inv_anti₀ h3 h2) (by positivity)
              (by positivity)
        _ = halfSpacePoissonConst n * 2 ^ (n + 1) / ‖p‖ ^ n := by
            rw [div_pow, pow_succ ‖p‖ n]
            field_simp
  rw [poissonExtension_of_mem hp, ← Real.norm_eq_abs, ← integral_const_mul]
  exact norm_integral_le_of_norm_le (hg.abs.const_mul _) (Eventually.of_forall hpt)

/-! ### `Lᵠ` data -/

variable {q : ℝ≥0∞} [Fact (1 ≤ q)] {θ : E → ℝ}

/-- Hölder: `P_z(x − ·) θ` is integrable for `θ ∈ L^q`, `z > 0`. -/
theorem integrable_halfSpacePoissonKernel_sub_mul (hθ : MemLp θ q volume) {z : ℝ} (hz : 0 < z)
    (x : E) :
    Integrable (fun y ↦ halfSpacePoissonKernel E z (x - y) * θ y) := by
  have hP : MemLp (fun y ↦ halfSpacePoissonKernel E z (x - y)) q.conjExponent volume :=
    (memLp_halfSpacePoissonKernel hz
      (by rw [ENNReal.conjExponent]; exact le_self_add)).comp_measurePreserving
      (Measure.measurePreserving_sub_left volume x)
  exact hP.integrable_mul hθ

/-- `P_z(·) θ(x − ·)` is integrable for `θ ∈ L^q`, `z > 0`. -/
theorem integrable_halfSpacePoissonKernel_mul_sub (hθ : MemLp θ q volume) {z : ℝ} (hz : 0 < z)
    (x : E) :
    Integrable (fun y ↦ halfSpacePoissonKernel E z y * θ (x - y)) := by
  simpa only [sub_sub_cancel] using
    (integrable_halfSpacePoissonKernel_sub_mul hθ hz x).comp_sub_left x

omit [Fact (1 ≤ q)] in
/-- Joint measurability of `(x, y) ↦ k(y) θ(x − y)` for continuous `k`. -/
theorem aestronglyMeasurable_mul_sub {k : E → ℝ} (hk : Continuous k)
    (hθ : AEStronglyMeasurable θ volume) :
    AEStronglyMeasurable (fun p : E × E ↦ k p.2 * θ (p.1 - p.2)) (volume.prod volume) :=
  (hk.comp continuous_snd).aestronglyMeasurable.mul
    ((hθ.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).comp_measurePreserving
      (measurePreserving_sub_prod volume volume))

/-- `|Θ(x, z)| ≤ ‖P_z‖_{q'} ‖θ‖_q` (Hölder). -/
theorem abs_poissonExtension_le (hθ : MemLp θ q volume) {z : ℝ} (hz : 0 < z) (x : E) :
    |poissonExtension θ (WithLp.toLp 2 (x, z))| ≤
      (eLpNorm (halfSpacePoissonKernel E z) q.conjExponent volume * eLpNorm θ q volume).toReal := by
  have hP := memLp_halfSpacePoissonKernel (E := E) hz (r := q.conjExponent)
    (by rw [ENNReal.conjExponent]; exact le_self_add)
  have hPx : MemLp (fun y ↦ halfSpacePoissonKernel E z (x - y)) q.conjExponent volume :=
    hP.comp_measurePreserving (Measure.measurePreserving_sub_left volume x)
  have hb : ‖poissonExtension θ (WithLp.toLp 2 (x, z))‖ₑ ≤
      eLpNorm (halfSpacePoissonKernel E z) q.conjExponent volume * eLpNorm θ q volume := by
    rw [poissonExtension_toLp hz]
    refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
    have hm : AEStronglyMeasurable (fun y ↦ halfSpacePoissonKernel E z (x - y) * θ y) volume :=
      hPx.aestronglyMeasurable.mul hθ.aestronglyMeasurable
    rw [← eLpNorm_one_eq_lintegral_eNorm hm,
      ← eLpNorm_comp_measurePreserving hP.aestronglyMeasurable
      (Measure.measurePreserving_sub_left volume x)]
    exact eLpNorm_smul_le_mul_eLpNorm (φ := fun y ↦ halfSpacePoissonKernel E z (x - y))
      hPx.aestronglyMeasurable hθ.aestronglyMeasurable
  rw [← Real.norm_eq_abs, ← ENNReal.ofReal_le_iff_le_toReal
    (ENNReal.mul_ne_top hP.eLpNorm_ne_top hθ.eLpNorm_ne_top), ofReal_norm]
  exact hb

/-- **Semigroup property of the extension**: `Θ(·, b + a) = P_b ∗ Θ(·, a)` for `a, b > 0`. -/
theorem poissonExtension_add (hθ : MemLp θ q volume) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (x : E) :
    poissonExtension θ (WithLp.toLp 2 (x, b + a)) =
      ∫ y, halfSpacePoissonKernel E b (x - y) * poissonExtension θ (WithLp.toLp 2 (y, a)) := by
  set F : E × E → ℝ := fun p ↦
    halfSpacePoissonKernel E b (x - p.1) * halfSpacePoissonKernel E a (p.1 - p.2) * θ p.2 with hF
  set C := halfSpacePoissonConst (finrank ℝ E) / a ^ finrank ℝ E
  have hFm : AEStronglyMeasurable F (volume.prod volume) :=
    ((((continuous_halfSpacePoissonKernel hb).comp (continuous_const.sub continuous_fst)).mul
      ((continuous_halfSpacePoissonKernel ha).comp
        (continuous_fst.sub continuous_snd))).aestronglyMeasurable).mul
      (hθ.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
  have hint : Integrable F (volume.prod volume) := by
    rw [integrable_prod_iff' hFm]
    refine ⟨Filter.Eventually.of_forall fun u ↦ ?_, ?_⟩
    · refine (((integrable_halfSpacePoissonKernel hb).comp_sub_left x).mul_bdd (c := C)
        ((continuous_halfSpacePoissonKernel ha).comp
          (continuous_id.sub continuous_const)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun y ↦ ?_)).mul_const (θ u)
      change ‖halfSpacePoissonKernel E a (y - u)‖ ≤ _
      rw [Real.norm_of_nonneg (halfSpacePoissonKernel_pos ha _).le]
      exact halfSpacePoissonKernel_le ha _
    · refine (integrable_halfSpacePoissonKernel_sub_mul hθ.norm (add_pos hb ha) x).congr
        (Filter.Eventually.of_forall fun u ↦ ?_)
      simp only [hF, norm_mul, Real.norm_of_nonneg (halfSpacePoissonKernel_pos hb _).le,
        Real.norm_of_nonneg (halfSpacePoissonKernel_pos ha _).le]
      rw [integral_mul_const, integral_halfSpacePoissonKernel_mul_halfSpacePoissonKernel ha hb]
  rw [poissonExtension_toLp (add_pos hb ha)]
  simp_rw [poissonExtension_toLp ha, ← integral_const_mul, ← mul_assoc]
  rw [integral_integral_swap (f := fun y u ↦
    halfSpacePoissonKernel E b (x - y) * halfSpacePoissonKernel E a (y - u) * θ u) hint]
  simp_rw [integral_mul_const, integral_halfSpacePoissonKernel_mul_halfSpacePoissonKernel ha hb]

/-- **Harmonicity**: for `g ∈ Lᵠ`, `1 ≤ q ≤ ∞`, the Poisson integral is harmonic in the open
upper half-space. -/
theorem harmonicOnNhd_poissonExtension (hθ : MemLp θ q volume) :
    InnerProductSpace.HarmonicOnNhd (poissonExtension θ) (upperHalfSpace E) := by
  intro p₀ hp₀
  have hz₀ : 0 < p₀.snd := hp₀
  -- `u(x, z) = P_{z−a} ∗ u(·, a)` with bounded `u(·, a)`, `a = z₀/2`
  set a := p₀.snd / 2 with ha_def
  have ha : 0 < a := half_pos hz₀
  set g : E → ℝ := fun y ↦ poissonExtension θ (WithLp.toLp 2 (y, a)) with hg
  have hgm : AEStronglyMeasurable g volume := by
    have : g = fun y ↦ ∫ u, halfSpacePoissonKernel E a (y - u) * θ u :=
      funext fun y ↦ poissonExtension_toLp ha θ y
    rw [this]
    exact AEStronglyMeasurable.integral_prod_right'
      (f := fun w : E × E ↦ halfSpacePoissonKernel E a (w.1 - w.2) * θ w.2)
      (((continuous_halfSpacePoissonKernel ha).comp
        (continuous_fst.sub continuous_snd)).aestronglyMeasurable.mul
        (hθ.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd))
  have hharm := harmonic_poissonExtension_of_abs_le hgm (abs_poissonExtension_le hθ ha)
  set c : 𝔼 := WithLp.toLp 2 (0, -a) with hc_def
  have hcs : ∀ p : 𝔼, (p + c).snd = p.snd - a := fun p ↦ by
    change p.snd + -a = p.snd - a; ring
  have hcf : ∀ p : 𝔼, (p + c).fst = p.fst := fun p ↦ by
    change p.fst + 0 = p.fst; rw [add_zero]
  have hrepr : ∀ p : 𝔼, a < p.snd → poissonExtension θ p = poissonExtension g (p + c) := by
    intro p hp
    have hpos : (p + c) ∈ upperHalfSpace E := by
      change 0 < (p + c).snd; rw [hcs]; exact sub_pos.2 hp
    have h := poissonExtension_add hθ ha (sub_pos.2 hp) p.fst
    have hp' : WithLp.toLp 2 (p.fst, p.snd) = p := rfl
    rw [sub_add_cancel, hp'] at h
    rw [h, poissonExtension_of_mem hpos, hcs, hcf]
  have hev : poissonExtension θ =ᶠ[𝓝 p₀] fun p ↦ poissonExtension g (p + c) := by
    filter_upwards [(isOpen_lt_snd a).mem_nhds (half_lt_self hz₀)] with p hp
    exact hrepr p hp
  have hmem : ∀ p : 𝔼, a < p.snd → p + c ∈ upperHalfSpace E := fun p hp ↦ by
    change 0 < (p + c).snd; rw [hcs]; exact sub_pos.2 hp
  refine (InnerProductSpace.harmonicAt_congr_nhds hev).2 ⟨?_, ?_⟩
  · have h : ContDiffAt ℝ 2 (poissonExtension g) (p₀ + c) :=
      (hharm.1.contDiffAt (isOpen_upperHalfSpace.mem_nhds
        (hmem p₀ (half_lt_self hz₀)))).of_le (WithTop.coe_le_coe.mpr le_top)
    exact h.comp p₀ ((contDiffAt_id (𝕜 := ℝ) (x := p₀)).add (contDiffAt_const (c := c)))
  · filter_upwards [(isOpen_lt_snd a).mem_nhds (half_lt_self hz₀)] with p hp
    rw [laplacian_comp_add_right, hharm.2 _ (hmem p hp)]
    rfl

/-- **`L^q` contraction**: `‖Θ(·, z)‖_q ≤ ‖θ‖_q` for `z > 0`. -/
theorem eLpNorm_poissonExtension_le (hθ : AEStronglyMeasurable θ volume) {z : ℝ} (hz : 0 < z) :
    eLpNorm (fun x ↦ poissonExtension θ (WithLp.toLp 2 (x, z))) q volume ≤
      eLpNorm θ q volume := by
  have hP := integrable_halfSpacePoissonKernel (E := E) hz
  rw [show (fun x ↦ poissonExtension θ (WithLp.toLp 2 (x, z))) =
    convolution (halfSpacePoissonKernel E z) θ (.lsmul ℝ ℝ) volume from
      funext (poissonExtension_toLp' hz θ)]
  simpa [lintegral_enorm_halfSpacePoissonKernel hz] using
    eLpNorm_convolution_lsmul_le (μ := volume) hP.1 hθ (Fact.out : 1 ≤ q)

/-- **Boundary values**: `Θ(·, z) → θ` in `L^q` as `z → 0⁺`, for `1 ≤ q < ∞`. -/
theorem tendsto_poissonExtension (hθ : MemLp θ q volume) (hq : q ≠ ⊤) :
    Filter.Tendsto
      (fun z : ℝ ↦ eLpNorm (fun x ↦ poissonExtension θ (WithLp.toLp 2 (x, z)) - θ x) q volume)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have hev : ∀ᶠ z : ℝ in 𝓝[>] 0, 0 < z := self_mem_nhdsWithin
  refine (tendsto_eLpNorm_convolution_sub_of_nonneg (μ := volume)
    (hev.mono fun z hz ↦ integrable_halfSpacePoissonKernel (E := E) hz)
    (hev.mono fun z hz ↦ .of_forall fun y ↦ halfSpacePoissonKernel_nonneg hz.le y)
    (hev.mono fun z hz ↦ integral_halfSpacePoissonKernel hz) (fun δ hδ ↦ ?_) Fact.out hq
    hθ).congr' (hev.mono fun z hz ↦ eLpNorm_congr_ae (.of_forall fun x ↦ ?_))
  · -- the tail: `P_z(y) ≤ z B(y)` for `‖y‖ ≥ δ`
    obtain ⟨B, hB, hPB⟩ := exists_halfSpacePoissonKernel_le_mul_of_le_norm (E := E) hδ
    have hlim : Tendsto (fun z : ℝ ↦ ENNReal.ofReal z * ∫⁻ y, ENNReal.ofReal (B y)) (𝓝[>] 0)
        (𝓝 0) := by
      have h := ENNReal.Tendsto.mul_const (b := ∫⁻ y, ENNReal.ofReal (B y))
        (ENNReal.tendsto_ofReal (tendsto_id (x := 𝓝 (0 : ℝ)))) (.inr hB.lintegral_lt_top.ne)
      simpa using h.mono_left nhdsWithin_le_nhds
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (.of_forall fun _ ↦ zero_le) (hev.mono fun z hz ↦ ?_)
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (setLIntegral_mono' measurableSet_ball.compl fun y hy ↦ ?_).trans
      (setLIntegral_le_lintegral _ _)
    rw [← ENNReal.ofReal_mul (le_of_lt hz), Real.eNorm_of_nonneg
      (halfSpacePoissonKernel_nonneg (le_of_lt hz) y)]
    exact ENNReal.ofReal_le_ofReal (hPB z hz y (by simpa using hy))
  · exact congrArg (· - θ x) (poissonExtension_toLp' hz θ x).symm

/-- **Maximum principle**: `θ ≤ M` a.e. implies `Θ ≤ M` in the open half-space. -/
theorem poissonExtension_le_of_ae_le (hθ : MemLp θ q volume) {M : ℝ} (hM : ∀ᵐ x, θ x ≤ M)
    {p : WithLp 2 (E × ℝ)} (hp : p ∈ upperHalfSpace E) :
    poissonExtension θ p ≤ M := by
  have hz : 0 < (WithLp.ofLp p).2 := hp
  rw [poissonExtension, ite_eq_left hz]
  set z := (WithLp.ofLp p).2
  set x := (WithLp.ofLp p).1
  have hK : Integrable (fun y ↦ halfSpacePoissonKernel E z (x - y) * M) :=
    ((integrable_halfSpacePoissonKernel hz).comp_sub_left x).mul_const M
  calc ∫ y, halfSpacePoissonKernel E z (x - y) * θ y
      ≤ ∫ y, halfSpacePoissonKernel E z (x - y) * M :=
        integral_mono_ae (integrable_halfSpacePoissonKernel_sub_mul hθ hz x) hK (by
          filter_upwards [hM] with y hy
          exact mul_le_mul_of_nonneg_left hy (halfSpacePoissonKernel_pos hz _).le)
    _ = M := by
        rw [integral_mul_const, integral_sub_left_eq_self (halfSpacePoissonKernel E z) volume x,
          integral_halfSpacePoissonKernel hz, one_mul]

/-! ### Elementary properties: linearity, order, symmetries, measurability -/

omit [Fact (1 ≤ q)] in
/-- Changing the boundary data on a null set does not change the Poisson integral. -/
theorem poissonExtension_congr_ae {ψ : E → ℝ} (h : θ =ᵐ[volume] ψ) :
    poissonExtension θ = poissonExtension ψ := by
  funext p
  unfold poissonExtension
  split_ifs
  · exact integral_congr_ae (h.mono fun y hy ↦ by dsimp only; rw [hy])
  · rfl

omit [Fact (1 ≤ q)] in
/-- `u_{−g} = −u_g`. -/
theorem poissonExtension_neg (θ : E → ℝ) (p : 𝔼) :
    poissonExtension (fun y ↦ -θ y) p = -poissonExtension θ p := by
  unfold poissonExtension
  split_ifs
  · simp_rw [mul_neg]
    exact integral_neg _
  · exact neg_zero.symm

omit [Fact (1 ≤ q)] in
/-- `u_{a g} = a u_g`. -/
theorem poissonExtension_const_mul (a : ℝ) (θ : E → ℝ) (p : 𝔼) :
    poissonExtension (fun y ↦ a * θ y) p = a * poissonExtension θ p := by
  unfold poissonExtension
  split_ifs
  · rw [← integral_const_mul]; congr 1; funext y; ring
  · rw [mul_zero]

/-- `u_{g − h} = u_g − u_h` for `g, h ∈ Lᵠ`. -/
theorem poissonExtension_sub {ψ : E → ℝ} (hθ : MemLp θ q volume) (hψ : MemLp ψ q volume)
    (p : 𝔼) :
    poissonExtension (fun y ↦ θ y - ψ y) p = poissonExtension θ p - poissonExtension ψ p := by
  by_cases hz : 0 < (WithLp.ofLp p).2
  · simp only [poissonExtension, ite_eq_left hz, mul_sub]
    exact integral_sub (integrable_halfSpacePoissonKernel_sub_mul hθ hz _)
      (integrable_halfSpacePoissonKernel_sub_mul hψ hz _)
  · simp only [poissonExtension, ite_eq_right hz, sub_zero]

omit [Fact (1 ≤ q)] in
/-- `g ≥ 0` implies `u_g ≥ 0`. -/
theorem poissonExtension_nonneg {g : E → ℝ} (hg : ∀ y, 0 ≤ g y) (p : 𝔼) :
    0 ≤ poissonExtension g p := by
  unfold poissonExtension
  split_ifs with hz
  · exact integral_nonneg fun y ↦ mul_nonneg (halfSpacePoissonKernel_nonneg hz.le _) (hg y)
  · exact le_rfl

/-- **Monotonicity**: `g ≤ h` a.e. implies `u_g ≤ u_h` in the open half-space (`g, h ∈ Lᵠ`). -/
theorem poissonExtension_mono {ψ : E → ℝ} (hθ : MemLp θ q volume) (hψ : MemLp ψ q volume)
    (h : θ ≤ᵐ[volume] ψ) {p : 𝔼} (hp : p ∈ upperHalfSpace E) :
    poissonExtension θ p ≤ poissonExtension ψ p := by
  have hz : 0 < (WithLp.ofLp p).2 := hp
  simp only [poissonExtension, ite_eq_left hz]
  exact integral_mono_ae (integrable_halfSpacePoissonKernel_sub_mul hθ hz _)
    (integrable_halfSpacePoissonKernel_sub_mul hψ hz _) (h.mono fun y hy ↦
      mul_le_mul_of_nonneg_left hy (halfSpacePoissonKernel_pos hz _).le)

/-- **Affine data**: `u_{a g + b} = a u_g + b` in the open half-space, for `g ∈ Lᵠ` (the constant
`b` need not be in `Lᵠ`). -/
theorem poissonExtension_affine (hθ : MemLp θ q volume) (a b : ℝ) {p : 𝔼}
    (hp : p ∈ upperHalfSpace E) :
    poissonExtension (fun x ↦ a * θ x + b) p = a * poissonExtension θ p + b := by
  have hz : 0 < (WithLp.ofLp p).2 := hp
  simp only [poissonExtension, ite_eq_left hz]
  set z := (WithLp.ofLp p).2
  set x := (WithLp.ofLp p).1
  have hK : Integrable (fun y ↦ halfSpacePoissonKernel E z (x - y)) :=
    (integrable_halfSpacePoissonKernel hz).comp_sub_left x
  have hθK : Integrable (fun y ↦ halfSpacePoissonKernel E z (x - y) * θ y) :=
    integrable_halfSpacePoissonKernel_sub_mul hθ hz x
  have hmass : ∫ y, halfSpacePoissonKernel E z (x - y) = 1 := by
    rw [integral_sub_left_eq_self, integral_halfSpacePoissonKernel hz]
  simp_rw [mul_add, show ∀ y, halfSpacePoissonKernel E z (x - y) * (a * θ y) =
      a * (halfSpacePoissonKernel E z (x - y) * θ y) from fun y ↦ by ring]
  rw [integral_add (hθK.const_mul a) (hK.mul_const b), integral_const_mul,
    integral_mul_const, hmass, one_mul]

omit [Fact (1 ≤ q)] in
/-- **Translation**: translating the data translates the Poisson integral horizontally. -/
theorem poissonExtension_comp_add_right (θ : E → ℝ) (a x : E) (z : ℝ) :
    poissonExtension (fun y ↦ θ (y + a)) (WithLp.toLp 2 (x, z)) =
      poissonExtension θ (WithLp.toLp 2 (x + a, z)) := by
  by_cases hz : 0 < z
  · rw [poissonExtension_toLp hz, poissonExtension_toLp hz]
    calc (∫ y, halfSpacePoissonKernel E z (x - y) * θ (y + a)) =
        ∫ y, halfSpacePoissonKernel E z (x + a - (y + a)) * θ (y + a) := by
          simp only [add_sub_add_right_eq_sub]
      _ = _ := integral_add_right_eq_self
        (fun y ↦ halfSpacePoissonKernel E z (x + a - y) * θ y) a
  · simp only [poissonExtension, hz, ite_false]

omit [Fact (1 ≤ q)] in
/-- **Dilation**: `u_{g(r ·)}(x, z) = u_g(r x, r z)` for `r > 0`. -/
theorem poissonExtension_comp_smul (θ : E → ℝ) {r : ℝ} (hr : 0 < r) (x : E) (z : ℝ) :
    poissonExtension (fun y ↦ θ (r • y)) (WithLp.toLp 2 (x, z)) =
      poissonExtension θ (WithLp.toLp 2 (r • x, r * z)) := by
  by_cases hz : 0 < z
  · rw [poissonExtension_toLp hz, poissonExtension_toLp (mul_pos hr hz)]
    have hchange := Measure.integral_comp_smul_of_nonneg volume
      (fun y ↦ halfSpacePoissonKernel E (r * z) (r • x - y) * θ y) r (hR := hr.le)
    simp only [smul_eq_mul] at hchange
    have hscaled : (∫ y, halfSpacePoissonKernel E (r * z) (r • x - r • y) * θ (r • y)) =
        (r ^ finrank ℝ E)⁻¹ * ∫ y, halfSpacePoissonKernel E z (x - y) * θ (r • y) := by
      simp_rw [← smul_sub, halfSpacePoissonKernel_smul hr, mul_assoc]
      exact integral_const_mul _ _
    apply mul_left_cancel₀ (inv_ne_zero (pow_ne_zero (finrank ℝ E) hr.ne'))
    exact hscaled.symm.trans hchange
  · have hrz : ¬0 < r * z :=
      not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos hr.le (le_of_not_gt hz))
    simp only [poissonExtension, hz, hrz, ite_false]

omit [Fact (1 ≤ q)] in
/-- **Joint measurability**: for `θ : ℝ → E → ℝ` jointly measurable, `(t, p) ↦ u_{θ t}(p)` is
measurable. -/
theorem measurable_poissonExtension_uncurry {θ : ℝ → E → ℝ}
    (hθ : Measurable (Function.uncurry θ)) :
    Measurable fun w : ℝ × 𝔼 ↦ poissonExtension (θ w.1) w.2 := by
  let P (w : (ℝ × 𝔼) × E) := (w.1.2.snd, w.1.2.fst - w.2)
  let Q (w : (ℝ × 𝔼) × E) := (w.1.1, w.2)
  have hp : Measurable P :=
    (((WithLp.sndL 2 ℝ E ℝ).continuous.comp continuous_fst.snd).prodMk
      (((WithLp.fstL 2 ℝ E ℝ).continuous.comp continuous_fst.snd).sub continuous_snd)).measurable
  have hq : Measurable Q := measurable_fst.fst.prodMk measurable_snd
  let F : (ℝ × 𝔼) × E → ℝ :=
    (Function.uncurry (halfSpacePoissonKernel E) ∘ P) * (Function.uncurry θ ∘ Q)
  have hF : StronglyMeasurable F :=
    (((measurable_halfSpacePoissonKernel_uncurry (E := E)).comp hp).mul
      (hθ.comp hq)).stronglyMeasurable
  have hheight : Measurable (fun w : ℝ × 𝔼 ↦ w.2.snd) :=
    (WithLp.sndL 2 ℝ E ℝ).continuous.measurable.comp measurable_snd
  have hset : MeasurableSet {w : ℝ × 𝔼 | 0 < w.2.snd} :=
    measurableSet_lt measurable_const hheight
  change Measurable (fun w : ℝ × 𝔼 ↦ if 0 < w.2.snd then ∫ y, F (w, y) else 0)
  exact Measurable.ite hset (hF.integral_prod_right' (ν := (volume : Measure E))).measurable
    measurable_const

end PDEResLib.Laplace
