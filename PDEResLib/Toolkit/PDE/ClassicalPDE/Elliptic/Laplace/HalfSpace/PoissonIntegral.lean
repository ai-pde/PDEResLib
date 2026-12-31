import PDEResLib.Toolkit.PDE.ClassicalPDE.Elliptic.Laplace.HalfSpace.PoissonKernel
import PDEResLib.Toolkit.PDE.ClassicalPDE.Elliptic.Laplace.HalfSpace.Reflection
import PDEResLib.Toolkit.PDE.ClassicalPDE.Elliptic.Laplace.Green.Ball
import PDEResLib.Toolkit.MeasureTheory.Convolution.ApproximateIdentity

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

/-- The linear function `p ↦ c p.snd` is `p ↦ ⟪p, c (0, 1)⟫`. -/
private theorem const_mul_snd_eq_inner (c : ℝ) :
    (fun q : 𝔼 ↦ c * q.snd) = fun q ↦ ⟪q, c • halfSpaceNormal E⟫ := by
  funext q
  rw [real_inner_smul_right, real_inner_comm, inner_halfSpaceNormal]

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
  set κ := min (1 / 4 : ℝ) (δ ^ 2 / (4 * (1 + A ^ 2))) with hκ
  have hκ1 : 4 * κ ≤ 1 := by
    have := min_le_left (1 / 4 : ℝ) (δ ^ 2 / (4 * (1 + A ^ 2))); linarith
  have hκ2 : 4 * κ * (1 + A ^ 2) ≤ δ ^ 2 := by
    have := min_le_right (1 / 4 : ℝ) (δ ^ 2 / (4 * (1 + A ^ 2)))
    calc 4 * κ * (1 + A ^ 2) ≤ 4 * (δ ^ 2 / (4 * (1 + A ^ 2))) * (1 + A ^ 2) := by gcongr
      _ = δ ^ 2 := by field_simp
  have hκ0 : 0 ≤ κ := le_min (by norm_num) (by positivity)
  have hs : ‖y‖ ≤ ‖p.fst - y‖ + A := by
    have := norm_sub_norm_le y p.fst
    rw [norm_sub_rev] at this; linarith
  have h1 : (1 + ‖y‖) ^ 2 ≤ 2 + 2 * ‖y‖ ^ 2 := by nlinarith [sq_nonneg (1 - ‖y‖)]
  have h2 : ‖y‖ ^ 2 ≤ 2 * ‖p.fst - y‖ ^ 2 + 2 * A ^ 2 := by
    have h2a : ‖y‖ ^ 2 ≤ (‖p.fst - y‖ + A) ^ 2 := by gcongr
    nlinarith [sq_nonneg (‖p.fst - y‖ - A)]
  have h3 : δ ^ 2 ≤ p.snd ^ 2 := by gcongr
  calc κ * (1 + ‖y‖) ^ 2 ≤ κ * (2 + 2 * ‖y‖ ^ 2) := by gcongr
    _ ≤ κ * (2 + 2 * (2 * ‖p.fst - y‖ ^ 2 + 2 * A ^ 2)) := by gcongr
    _ = (4 * κ) * ‖p.fst - y‖ ^ 2 + (2 * κ + 4 * κ * A ^ 2) := by ring
    _ ≤ 1 * ‖p.fst - y‖ ^ 2 + 4 * κ * (1 + A ^ 2) := by
        gcongr
        linarith
    _ ≤ ‖p.fst - y‖ ^ 2 + p.snd ^ 2 := by linarith

/-- **Uniform majorant**: for `δ ≤ p.snd ≤ M` and `‖p.fst‖ ≤ A`,
`P_{p.snd}(p.fst − y) ≤ C_{δ,A,M} (1 + ‖y‖)^{−(n+1)}`. -/
theorem halfSpacePoissonKernel_le_bound {δ A M : ℝ} (hδ : 0 < δ) {p : 𝔼} (hp : δ ≤ p.snd)
    (hpM : p.snd ≤ M) (hpA : ‖p.fst‖ ≤ A) (y : E) :
    halfSpacePoissonKernel E p.snd (p.fst - y) ≤
      halfSpacePoissonConst (finrank ℝ E) * M /
          (min (1 / 4) (δ ^ 2 / (4 * (1 + A ^ 2)))) ^ ((finrank ℝ E + 1 : ℝ) / 2) *
        (1 + ‖y‖) ^ (-((finrank ℝ E : ℝ) + 1)) := by
  set n := finrank ℝ E with hn
  set κ := min (1 / 4 : ℝ) (δ ^ 2 / (4 * (1 + A ^ 2))) with hκ
  have hκ0 : 0 < κ := lt_min (by norm_num) (by positivity)
  have hD := denom_ge hδ hp hpA y
  have hs1 : 0 < 1 + ‖y‖ := by positivity
  have hc := halfSpacePoissonConst_pos n
  have hM : 0 < M := by linarith
  have hsq : ((1 + ‖y‖) ^ 2) ^ ((n + 1 : ℝ) / 2) = (1 + ‖y‖) ^ (n + 1) := by
    rw [← Real.rpow_natCast (1 + ‖y‖) 2, ← Real.rpow_mul hs1.le]
    have h : ((2 : ℕ) : ℝ) * ((n + 1 : ℝ) / 2) = ((n + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [h, Real.rpow_natCast]
  have h1 : (κ * (1 + ‖y‖) ^ 2) ^ ((n + 1 : ℝ) / 2) ≤
      (‖p.fst - y‖ ^ 2 + p.snd ^ 2) ^ ((n + 1 : ℝ) / 2) :=
    Real.rpow_le_rpow (by positivity) hD (by positivity)
  have h2 : (κ * (1 + ‖y‖) ^ 2) ^ ((n + 1 : ℝ) / 2) =
      κ ^ ((n + 1 : ℝ) / 2) * (1 + ‖y‖) ^ (n + 1) := by
    rw [Real.mul_rpow hκ0.le (sq_nonneg _), hsq]
  have h3 : (1 + ‖y‖) ^ (-((n : ℝ) + 1)) = ((1 + ‖y‖) ^ (n + 1))⁻¹ := by
    rw [Real.rpow_neg hs1.le]
    congr 1
    have : ((n : ℝ) + 1) = ((n + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [this, Real.rpow_natCast]
  have hκe : 0 < κ ^ ((n + 1 : ℝ) / 2) := Real.rpow_pos_of_pos hκ0 _
  have hpw : 0 < (1 + ‖y‖) ^ (n + 1) := by positivity
  rw [halfSpacePoissonKernel, ← hn, h3]
  calc halfSpacePoissonConst n * p.snd / (‖p.fst - y‖ ^ 2 + p.snd ^ 2) ^ ((n + 1 : ℝ) / 2)
      ≤ halfSpacePoissonConst n * M / (κ ^ ((n + 1 : ℝ) / 2) * (1 + ‖y‖) ^ (n + 1)) := by
        apply div_le_div₀ (mul_pos hc hM).le (mul_le_mul_of_nonneg_left hpM hc.le)
          (mul_pos hκe hpw)
        rw [← h2]; exact h1
    _ = halfSpacePoissonConst n * M / κ ^ ((n + 1 : ℝ) / 2) * ((1 + ‖y‖) ^ (n + 1))⁻¹ := by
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
  set b : 𝔼 := WithLp.toLp 2 (y, 0) with hb
  set c := halfSpacePoissonConst (finrank ℝ E)
  set n := finrank ℝ E with hn
  have heq : (fun q : 𝔼 ↦ halfSpacePoissonKernel E q.snd (q.fst - y)) =
      fun q ↦ (c * q.snd) * (‖q - b‖ ^ (n + 1))⁻¹ :=
    funext fun q ↦ halfSpacePoissonKernel_eq_inv_norm_pow q y
  have hf : ContDiffAt ℝ 2 (fun q : 𝔼 ↦ c * q.snd) p :=
    (contDiff_const.mul (WithLp.sndL 2 ℝ E ℝ).contDiff).contDiffAt
  have hg1 : gradient (fun q : 𝔼 ↦ c * q.snd) p = c • halfSpaceNormal E := by
    rw [const_mul_snd_eq_inner]
    set v : 𝔼 := c • halfSpaceNormal E
    have hfd : HasFDerivAt (fun q : 𝔼 ↦ ⟪q, v⟫) (toDual ℝ 𝔼 v) p := by
      have h1 : (fun q : 𝔼 ↦ ⟪q, v⟫) = fun q ↦ toDual ℝ 𝔼 v q := by
        funext q; rw [toDual_apply_apply, real_inner_comm]
      rw [h1]; exact (toDual ℝ 𝔼 v).hasFDerivAt
    exact (hasGradientAt_iff_hasFDerivAt.mpr hfd).gradient
  have hΔ1 : Δ (fun q : 𝔼 ↦ c * q.snd) p = 0 := by
    rw [const_mul_snd_eq_inner]; exact laplacian_inner_left _ p
  have hg2 : gradient (fun q : 𝔼 ↦ (‖q - b‖ ^ (n + 1))⁻¹) p
      = (-(((n : ℝ) + 1) * (‖p - b‖ ^ (n + 2 + 1))⁻¹)) • (p - b) :=
    (hasGradientAt_inv_pow_norm_sub n hp).gradient
  have hΔ2 : Δ (fun q : 𝔼 ↦ (‖q - b‖ ^ (n + 1))⁻¹) p
      = 2 * ((n : ℝ) + 1) * (‖p - b‖ ^ (n + 2 + 1))⁻¹ := by
    have h := laplacian_inv_pow_norm_sub (E := 𝔼) hp
    rw [finrank_withLp_prod, ← hn] at h
    rw [h]
    push_cast
    ring_nf
  rw [heq, laplacian_mul hf (contDiffAt_inv_pow_norm_sub hp (n + 1)), hΔ1, hΔ2, hg1, hg2,
    real_inner_smul_left, real_inner_smul_right, inner_halfSpaceNormal, WithLp.sub_snd]
  have : b.snd = 0 := rfl
  rw [this]
  ring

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
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  by_cases hp : p ∈ upperHalfSpace E
  · rw [poissonExtension_of_mem hp]
    have hz : 0 < p.snd := hp
    have hK : Integrable (fun y ↦ halfSpacePoissonKernel E p.snd (p.fst - y)) :=
      (integrable_halfSpacePoissonKernel hz).comp_sub_left p.fst
    calc |∫ y, halfSpacePoissonKernel E p.snd (p.fst - y) * g y|
        ≤ ∫ y, |halfSpacePoissonKernel E p.snd (p.fst - y) * g y| :=
          abs_integral_le_integral_abs
      _ ≤ ∫ y, halfSpacePoissonKernel E p.snd (p.fst - y) * C :=
          integral_mono (integrable_halfSpacePoissonKernel_sub_mul_of_abs_le hg hC hz p.fst).abs
            (hK.mul_const C) fun y ↦ by
              rw [abs_mul, abs_of_nonneg (halfSpacePoissonKernel_nonneg hz.le _)]
              exact mul_le_mul_of_nonneg_left (hC y) (halfSpacePoissonKernel_nonneg hz.le _)
      _ = C := by
          rw [integral_mul_const, integral_sub_left_eq_self (halfSpacePoissonKernel E p.snd)
            volume p.fst, integral_halfSpacePoissonKernel hz, one_mul]
  · rw [poissonExtension_of_nonpos g (not_lt.mp hp), abs_zero]
    exact hC0

/-- **Continuity of the Poisson integral** of bounded measurable data in the open half-space. -/
theorem continuousOn_poissonExtension {g : E → ℝ} (hg : AEStronglyMeasurable g volume) {C : ℝ}
    (hC : ∀ y, |g y| ≤ C) : ContinuousOn (poissonExtension g) (upperHalfSpace E) := by
  intro p₀ hp₀
  have hp₀' : (0 : ℝ) < p₀.snd := hp₀
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  apply ContinuousAt.continuousWithinAt
  set δ := p₀.snd / 2 with hδ
  set A := ‖p₀.fst‖ + p₀.snd / 2 with hA
  set M := p₀.snd + p₀.snd / 2 with hM
  set κ := min (1 / 4 : ℝ) (δ ^ 2 / (4 * (1 + A ^ 2))) with hκ
  set B : E → ℝ := fun y ↦ halfSpacePoissonConst (finrank ℝ E) * M /
    κ ^ ((finrank ℝ E + 1 : ℝ) / 2) * (1 + ‖y‖) ^ (-((finrank ℝ E : ℝ) + 1)) * C with hB
  have hδ0 : 0 < δ := by positivity
  have hnhds : closedBall p₀ (p₀.snd / 2) ∈ 𝓝 p₀ := closedBall_mem_nhds p₀ (by positivity)
  have hbd : ∀ p ∈ closedBall p₀ (p₀.snd / 2), δ ≤ p.snd ∧ p.snd ≤ M ∧ ‖p.fst‖ ≤ A := by
    intro p hp
    obtain ⟨h1, h2, h3⟩ := mem_closedBall_bounds hp
    exact ⟨by linarith, h2, h3⟩
  have hev : poissonExtension g =ᶠ[𝓝 p₀]
      fun p ↦ ∫ y, halfSpacePoissonKernel E p.snd (p.fst - y) * g y := by
    filter_upwards [isOpen_upperHalfSpace.mem_nhds hp₀] with p hp
    exact poissonExtension_of_mem hp
  refine ContinuousAt.congr ?_ hev.symm
  refine continuousAt_of_dominated (bound := B) ?_ ?_ ?_ ?_
  · filter_upwards [hnhds] with p hp
    have h := (hbd p hp).1
    exact ((continuous_halfSpacePoissonKernel (by linarith)).comp
      (continuous_const.sub continuous_id)).aestronglyMeasurable.mul hg
  · filter_upwards [hnhds] with p hp
    refine Eventually.of_forall fun y ↦ ?_
    obtain ⟨h1, h2, h3⟩ := hbd p hp
    have hK0 := halfSpacePoissonKernel_nonneg (E := E) (z := p.snd) (by linarith) (p.fst - y)
    have hb := halfSpacePoissonKernel_le_bound hδ0 h1 h2 h3 y
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hK0]
    exact mul_le_mul hb (hC y) (abs_nonneg _) (hK0.trans hb)
  · exact (integrable_one_add_norm_rpow_neg.const_mul _).mul_const _
  · exact Eventually.of_forall fun y ↦
      (contDiffAt_halfSpacePoissonKernel y (ne_toLp_of_mem hp₀ y)).continuousAt.mul
        continuousAt_const

/-- **Spherical mean value property of the Poisson integral** of bounded measurable data on every
closed ball in the open half-space. -/
theorem sphere_mean_value_poissonExtension {g : E → ℝ} (hg : AEStronglyMeasurable g volume)
    {C : ℝ} (hC : ∀ y, |g y| ≤ C) {p₀ : 𝔼} {r : ℝ} (hr : 0 < r)
    (hB : closedBall p₀ r ⊆ upperHalfSpace E) :
    poissonExtension g p₀ = ⨍ p in sphere p₀ r, poissonExtension g p ∂μHE[finrank ℝ 𝔼 - 1] := by
  have hδ : 0 < p₀.snd - r := snd_sub_pos_of_closedBall_subset hr hB
  set κ := min (1 / 4 : ℝ) ((p₀.snd - r) ^ 2 / (4 * (1 + (‖p₀.fst‖ + r) ^ 2))) with hκ
  set B : E → ℝ := fun y ↦ halfSpacePoissonConst (finrank ℝ E) * (p₀.snd + r) /
    κ ^ ((finrank ℝ E + 1 : ℝ) / 2) * (1 + ‖y‖) ^ (-((finrank ℝ E : ℝ) + 1)) * C with hB'
  have hBint : Integrable B volume := (integrable_one_add_norm_rpow_neg.const_mul _).mul_const _
  have hbound : ∀ p ∈ closedBall p₀ r, ∀ y,
      |halfSpacePoissonKernel E p.snd (p.fst - y) * g y| ≤ B y := by
    intro p hp y
    obtain ⟨h1, h2, h3⟩ := mem_closedBall_bounds hp
    have hK0 := halfSpacePoissonKernel_nonneg (E := E) (z := p.snd) (by linarith) (p.fst - y)
    have hb := halfSpacePoissonKernel_le_bound hδ h1 h2 h3 y
    rw [abs_mul, abs_of_nonneg hK0]
    exact mul_le_mul hb (hC y) (abs_nonneg _) (hK0.trans hb)
  have : IsFiniteMeasure ((μHE[finrank ℝ 𝔼 - 1] : Measure 𝔼).restrict (sphere p₀ r)) :=
    isFiniteMeasure_restrict_sphere p₀ hr
  have hσpos : 0 < (μHE[finrank ℝ 𝔼 - 1] : Measure 𝔼).real (sphere p₀ r) :=
    measureReal_sphere_pos p₀ hr
  set σ := (μHE[finrank ℝ 𝔼 - 1] : Measure 𝔼).real (sphere p₀ r) with hσ
  have hS : sphere p₀ r ⊆ closedBall p₀ r := sphere_subset_closedBall
  have hmS : MeasurableSet (sphere p₀ r) := isClosed_sphere.measurableSet
  set μS : Measure 𝔼 := (μHE[finrank ℝ 𝔼 - 1] : Measure 𝔼).restrict (sphere p₀ r) with hμS
  -- Fubini for `(p, y) ↦ P_{p.snd}(p.fst − y) g(y)`
  set F : 𝔼 × E → ℝ := fun w ↦ halfSpacePoissonKernel E w.1.snd (w.1.fst - w.2) * g w.2
    with hF
  have hFmeas : AEStronglyMeasurable F (μS.prod volume) :=
    measurable_kernel_pair.aestronglyMeasurable.mul
      (hg.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
  have hae : ∀ᵐ w ∂(μS.prod (volume : Measure E)), w.1 ∈ sphere p₀ r := by
    rw [ae_iff]
    have hset : {w : 𝔼 × E | ¬ w.1 ∈ sphere p₀ r} = (sphere p₀ r)ᶜ ×ˢ univ := by
      ext w
      simp only [mem_ofPred_eq, mem_prod, mem_compl_iff, mem_univ, and_true]
    rw [hset, Measure.prod_prod, hμS, Measure.restrict_apply hmS.compl, compl_inter_self,
      measure_empty, zero_mul]
  have hFint : Integrable F (μS.prod volume) := by
    refine Integrable.mono' (g := fun w ↦ B w.2) ?_ hFmeas ?_
    · have h := (integrable_const (1 : ℝ) : Integrable (fun _ : 𝔼 ↦ (1 : ℝ)) μS).mul_prod hBint
      simpa using h
    · filter_upwards [hae] with w hw
      rw [Real.norm_eq_abs]
      exact hbound w.1 (hS hw) w.2
  have hswap : ∫ p : 𝔼, ∫ y, halfSpacePoissonKernel E p.snd (p.fst - y) * g y ∂volume ∂μS
      = ∫ y, ∫ p : 𝔼, halfSpacePoissonKernel E p.snd (p.fst - y) * g y ∂μS ∂volume :=
    integral_integral_swap (f := fun (p : 𝔼) y ↦ halfSpacePoissonKernel E p.snd (p.fst - y) * g y)
      hFint
  -- mean value property of the kernel
  have hmvK : ∀ y, ∫ p : 𝔼, halfSpacePoissonKernel E p.snd (p.fst - y) ∂μS =
      σ * halfSpacePoissonKernel E p₀.snd (p₀.fst - y) := by
    intro y
    have h := mean_value_sphere isOpen_upperHalfSpace hB (contDiffOn_halfSpacePoissonKernel y)
      (fun p hp ↦ laplacian_halfSpacePoissonKernel y (ne_toLp_of_mem hp y)) hr
    rw [setAverage_eq, smul_eq_mul] at h
    rw [h, ← mul_assoc, mul_inv_cancel₀ hσpos.ne', one_mul]
  have hsph : EqOn (poissonExtension g)
      (fun p ↦ ∫ y, halfSpacePoissonKernel E p.snd (p.fst - y) * g y) (sphere p₀ r) :=
    fun p hp ↦ poissonExtension_of_mem (hB (hS hp))
  rw [setAverage_eq, smul_eq_mul, setIntegral_congr_fun hmS hsph,
    poissonExtension_of_mem (hB (mem_closedBall_self hr.le))]
  change _ = σ⁻¹ * ∫ p : 𝔼, ∫ y, halfSpacePoissonKernel E p.snd (p.fst - y) * g y ∂volume ∂μS
  rw [hswap]
  simp_rw [integral_mul_const, hmvK]
  rw [← integral_const_mul]
  simp_rw [← mul_assoc, inv_mul_cancel₀ hσpos.ne', one_mul]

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
  set n := finrank ℝ E with hn
  set c := halfSpacePoissonConst n with hc_def
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  have hc : 0 < c := halfSpacePoissonConst_pos n
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  set ε' := ε / 4 with hε'
  have hε'0 : 0 < ε' := by positivity
  obtain ⟨δ, hδ0, hδ⟩ := Metric.continuousAt_iff.mp hgc ε' hε'0
  set J := ∫ y : E, (1 + ‖y - x₀‖) ^ (-((n : ℝ) + 1)) with hJ
  have hJint : Integrable (fun y : E ↦ (1 + ‖y - x₀‖) ^ (-((n : ℝ) + 1))) volume :=
    integrable_one_add_norm_rpow_neg.comp_sub_right x₀
  have hJ0 : 0 ≤ J := integral_nonneg fun y ↦ Real.rpow_nonneg (by positivity) _
  set q := (2 * ((1 + δ) / δ)) ^ (n + 1) with hq
  have hq0 : 0 < q := by positivity
  set Λ := 2 * C * c * q with hΛ
  have hΛ0 : 0 ≤ Λ := by positivity
  set η := min (δ / 2) (ε / (2 * (Λ * J + 1))) with hη
  have hη0 : 0 < η := lt_min (by positivity) (by positivity)
  refine ⟨η, hη0, fun p hp hpd ↦ ?_⟩
  have hp' : (0 : ℝ) < p.snd := hp
  rw [dist_eq_norm] at hpd
  have hpf : ‖p.fst - x₀‖ < η := by
    have h : ‖p.fst - x₀‖ ≤ ‖p - WithLp.toLp 2 (x₀, 0)‖ :=
      WithLp.norm_fst_le (x := p - WithLp.toLp 2 (x₀, 0))
    exact lt_of_le_of_lt h hpd
  have hps : p.snd < η := by
    have h : ‖p.snd - 0‖ ≤ ‖p - WithLp.toLp 2 (x₀, 0)‖ :=
      WithLp.norm_snd_le (x := p - WithLp.toLp 2 (x₀, 0))
    rw [sub_zero, Real.norm_eq_abs, abs_of_pos hp'] at h
    exact lt_of_le_of_lt h hpd
  have hηδ : η ≤ δ / 2 := min_le_left _ _
  have hηε : η ≤ ε / (2 * (Λ * J + 1)) := min_le_right _ _
  set K : E → ℝ := fun y ↦ halfSpacePoissonKernel E p.snd (p.fst - y) with hK_def
  have hKint : Integrable K := (integrable_halfSpacePoissonKernel hp').comp_sub_left p.fst
  have hKg := integrable_halfSpacePoissonKernel_sub_mul_of_abs_le hg hC hp' p.fst
  have hmass : ∫ y, K y = 1 := by
    rw [hK_def, integral_sub_left_eq_self (halfSpacePoissonKernel E p.snd) volume p.fst,
      integral_halfSpacePoissonKernel hp']
  -- the difference as an integral
  have hdiff : poissonExtension g p - g x₀ = ∫ y, K y * (g y - g x₀) := by
    simp_rw [mul_sub]
    rw [integral_sub hKg (hKint.mul_const _), integral_mul_const, hmass, one_mul,
      poissonExtension_of_mem hp]
  -- the pointwise majorant
  set h : E → ℝ := fun y ↦ ε' * K y + p.snd * Λ * (1 + ‖y - x₀‖) ^ (-((n : ℝ) + 1)) with hh
  have hhint : Integrable h volume := (hKint.const_mul _).add (hJint.const_mul _)
  have hpt : ∀ y, ‖K y * (g y - g x₀)‖ ≤ h y := by
    intro y
    have hK0 : 0 ≤ K y := halfSpacePoissonKernel_nonneg hp'.le _
    have hrp : 0 ≤ (1 + ‖y - x₀‖) ^ (-((n : ℝ) + 1)) := Real.rpow_nonneg (by positivity) _
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hK0]
    by_cases hy : dist y x₀ < δ
    · have h1 := (hδ hy).le
      rw [Real.dist_eq] at h1
      have h2 : K y * |g y - g x₀| ≤ ε' * K y := by
        rw [mul_comm ε']; exact mul_le_mul_of_nonneg_left h1 hK0
      have h3 : 0 ≤ p.snd * Λ * (1 + ‖y - x₀‖) ^ (-((n : ℝ) + 1)) := by positivity
      simp only [hh]; linarith
    · push Not at hy
      rw [dist_eq_norm] at hy
      have hg2 : |g y - g x₀| ≤ 2 * C := by
        calc |g y - g x₀| ≤ |g y| + |g x₀| := abs_sub _ _
          _ ≤ C + C := add_le_add (hC _) (hC _)
          _ = 2 * C := by ring
      have hfar : ‖y - x₀‖ / 2 ≤ ‖p.fst - y‖ := by
        have h1 : ‖y - x₀‖ ≤ ‖y - p.fst‖ + ‖p.fst - x₀‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
        rw [norm_sub_rev y p.fst] at h1
        linarith
      have hfarpos : 0 < ‖p.fst - y‖ := by linarith
      have hK1 := halfSpacePoissonKernel_le_div_norm_pow hp'.le (norm_pos_iff.mp hfarpos)
      have hkey : 1 + ‖y - x₀‖ ≤ ‖p.fst - y‖ * (2 * ((1 + δ) / δ)) := by
        have h1 : 1 + ‖y - x₀‖ ≤ ‖y - x₀‖ * ((1 + δ) / δ) := by
          rw [← mul_div_assoc, le_div_iff₀ hδ0]; nlinarith
        calc 1 + ‖y - x₀‖ ≤ ‖y - x₀‖ * ((1 + δ) / δ) := h1
          _ ≤ (2 * ‖p.fst - y‖) * ((1 + δ) / δ) := by gcongr; linarith
          _ = _ := by ring
      have hpow : (1 + ‖y - x₀‖) ^ (n + 1) ≤ ‖p.fst - y‖ ^ (n + 1) * q := by
        rw [hq, ← mul_pow]; exact pow_le_pow_left₀ (by positivity) hkey _
      have hrpow : (1 + ‖y - x₀‖) ^ (-((n : ℝ) + 1)) = ((1 + ‖y - x₀‖) ^ (n + 1))⁻¹ := by
        rw [Real.rpow_neg (by positivity)]
        congr 1
        have : ((n : ℝ) + 1) = ((n + 1 : ℕ) : ℝ) := by push_cast; ring
        rw [this, Real.rpow_natCast]
      have hT : 0 < ‖p.fst - y‖ ^ (n + 1) := by positivity
      have hSp : 0 < (1 + ‖y - x₀‖) ^ (n + 1) := by positivity
      have hstep : c * p.snd / ‖p.fst - y‖ ^ (n + 1)
          ≤ p.snd * (c * q) * ((1 + ‖y - x₀‖) ^ (n + 1))⁻¹ := by
        rw [← div_eq_mul_inv, div_le_div_iff₀ hT hSp]
        have := mul_le_mul_of_nonneg_left hpow (by positivity : 0 ≤ c * p.snd)
        nlinarith
      have h2 : K y * |g y - g x₀| ≤ p.snd * Λ * (1 + ‖y - x₀‖) ^ (-((n : ℝ) + 1)) := by
        calc K y * |g y - g x₀| ≤ K y * (2 * C) := mul_le_mul_of_nonneg_left hg2 hK0
          _ ≤ (c * p.snd / ‖p.fst - y‖ ^ (n + 1)) * (2 * C) :=
              mul_le_mul_of_nonneg_right hK1 (by positivity)
          _ ≤ (p.snd * (c * q) * ((1 + ‖y - x₀‖) ^ (n + 1))⁻¹) * (2 * C) :=
              mul_le_mul_of_nonneg_right hstep (by positivity)
          _ = p.snd * Λ * (1 + ‖y - x₀‖) ^ (-((n : ℝ) + 1)) := by rw [hrpow, hΛ]; ring
      have h3 : 0 ≤ ε' * K y := by positivity
      simp only [hh]; linarith
  -- integrate the majorant
  have hint_h : ∫ y, h y = ε' + p.snd * Λ * J := by
    simp only [hh]
    rw [integral_add (hKint.const_mul _) (hJint.const_mul _), integral_const_mul,
      integral_const_mul, hmass, mul_one]
  have hbound : |poissonExtension g p - g x₀| ≤ ε' + p.snd * Λ * J := by
    rw [hdiff, ← Real.norm_eq_abs, ← hint_h]
    exact norm_integral_le_of_norm_le hhint (Eventually.of_forall hpt)
  have hB : p.snd * Λ * J ≤ ε / 2 := by
    have h1 : p.snd * Λ * J ≤ η * (Λ * J) := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_right hps.le (by positivity)
    have h2 : η * (Λ * J) ≤ ε / (2 * (Λ * J + 1)) * (Λ * J) :=
      mul_le_mul_of_nonneg_right hηε (by positivity)
    have h3 : ε / (2 * (Λ * J + 1)) * (Λ * J) ≤ ε / 2 := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [mul_nonneg hΛ0 hJ0]
    linarith
  rw [Real.dist_eq]
  linarith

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
  rcases lt_or_eq_of_le (show (0 : ℝ) ≤ p.snd from hp) with hpos | hzero
  · have hcont : ContinuousAt (poissonExtension g) p :=
      (continuousOn_poissonExtension hg.aestronglyMeasurable hC).continuousAt
        (isOpen_upperHalfSpace.mem_nhds hpos)
    have heq : poissonSolution g =ᶠ[𝓝 p] poissonExtension g := by
      filter_upwards [isOpen_upperHalfSpace.mem_nhds hpos] with q hq
      exact poissonSolution_of_mem g hq
    exact (hcont.congr heq.symm).continuousWithinAt
  · have hp0 : p.snd = 0 := hzero.symm
    have hpl : p = WithLp.toLp 2 (p.fst, 0) := by rw [← hp0]; rfl
    have hval : poissonSolution g p = g p.fst := poissonSolution_of_nonpos g hp0.le
    have hset : {p : 𝔼 | 0 ≤ p.snd} = upperHalfSpace E ∪ {p | p.snd = 0} := by
      ext q
      simp only [mem_ofPred_eq, mem_union, mem_upperHalfSpace]
      constructor
      · intro h
        rcases lt_or_eq_of_le h with h' | h'
        · exact Or.inl h'
        · exact Or.inr h'.symm
      · rintro (h | h)
        · exact h.le
        · exact h.symm.le
    rw [ContinuousWithinAt, hval, hset, nhdsWithin_union]
    refine Tendsto.sup ?_ ?_
    · have h1 := tendsto_poissonExtension_boundary hg.aestronglyMeasurable hC
        (hg.continuousAt (x := p.fst))
      rw [← hpl] at h1
      refine h1.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with q hq
      exact (poissonSolution_of_mem g hq).symm
    · have h2 : Tendsto (fun q : 𝔼 ↦ g q.fst) (𝓝[{q | q.snd = 0}] p) (𝓝 (g p.fst)) :=
        ((hg.comp (WithLp.fstL 2 ℝ E ℝ).continuous).tendsto p).mono_left nhdsWithin_le_nhds
      refine h2.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with q hq
      exact (poissonSolution_of_nonpos g (le_of_eq hq)).symm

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
  set n := finrank ℝ E
  have hc := halfSpacePoissonConst_pos n
  set k : 𝔼 → ℝ := fun q ↦ halfSpacePoissonKernel E q.snd (q.fst - u) with hk
  set e : 𝔼 := a • halfSpaceNormal E with he
  have hesnd : ∀ q : 𝔼, (q + e).snd = q.snd + a := fun q ↦ by
    rw [WithLp.add_snd, he, WithLp.smul_snd, halfSpaceNormal_snd, smul_eq_mul, mul_one]
  have hefst : ∀ q : 𝔼, (q + e).fst = q.fst := fun q ↦ by
    rw [WithLp.add_fst, he, WithLp.smul_fst, halfSpaceNormal_fst, smul_zero, add_zero]
  set V : 𝔼 → ℝ := fun q ↦ k (q + e) with hV
  set g : E → ℝ := fun y ↦ halfSpacePoissonKernel E a (y - u) with hg
  have hne : ∀ q : 𝔼, 0 ≤ q.snd → q + e ≠ WithLp.toLp 2 (u, 0) := fun q hq ↦
    ne_toLp_of_mem (show 0 < (q + e).snd by rw [hesnd]; linarith) u
  have hVdiff : ∀ q : 𝔼, 0 ≤ q.snd → ContDiffAt ℝ 2 V q := fun q hq ↦ by
    have harg : ContDiffAt ℝ 2 (fun x : 𝔼 ↦ x + e) q :=
      contDiffAt_id.add contDiffAt_const
    have h := (contDiffAt_halfSpacePoissonKernel u (hne q hq)).comp q harg
    simpa only [hV, hk, Function.comp_def] using h
  have hV2 : ContDiffOn ℝ 2 V (upperHalfSpace E) := fun q hq ↦
    (hVdiff q (le_of_lt hq)).contDiffWithinAt
  have hVharm : ∀ q ∈ upperHalfSpace E, Δ V q = 0 := by
    intro q hq
    rw [hV, laplacian_comp_add_right k e q]
    exact laplacian_halfSpacePoissonKernel u (hne q (le_of_lt hq))
  have hVcont : ContinuousOn V {q : 𝔼 | 0 ≤ q.snd} := fun q hq ↦
    (hVdiff q hq).continuousAt.continuousWithinAt
  have hgc : Continuous g :=
    (continuous_halfSpacePoissonKernel ha).comp (continuous_id.sub continuous_const)
  have hbdry : ∀ y : E, V (WithLp.toLp 2 (y, 0)) = g y := fun y ↦ by
    simp only [hV, hk, hg, hesnd, hefst, WithLp.toLp_fst, WithLp.toLp_snd, zero_add]
  have hgb : ∀ y, |g y| ≤ halfSpacePoissonConst n / a ^ n := fun y ↦ by
    rw [abs_of_nonneg (halfSpacePoissonKernel_nonneg ha.le _)]
    exact halfSpacePoissonKernel_le ha _
  have hVbdd : ∀ q : 𝔼, 0 ≤ q.snd → |V q| ≤ halfSpacePoissonConst n / a ^ n := by
    intro q hq
    have hpos : 0 < (q + e).snd := by rw [hesnd]; linarith
    simp only [hV, hk]
    rw [abs_of_nonneg (halfSpacePoissonKernel_nonneg hpos.le _)]
    refine (halfSpacePoissonKernel_le hpos _).trans ?_
    rw [hesnd]
    exact div_le_div_of_nonneg_left hc.le (pow_pos ha n)
      (pow_le_pow_left₀ ha.le (by linarith) n)
  have hrep := eq_poissonExtension_of_bounded hV2 hVharm hVcont hgc hgb hbdry hVbdd
    (WithLp.toLp 2 (x, b)) (show (0 : ℝ) < b from hb)
  rw [poissonExtension_toLp hb] at hrep
  rw [← hrep]
  simp only [hV, hk, hesnd, hefst, WithLp.toLp_fst, WithLp.toLp_snd]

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
      have hnorm : ‖(WithLp.toLp 2 (y, (0 : ℝ)) : 𝔼)‖ = ‖y‖ := by
        rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2]
        simp
      have h1 : ‖p‖ / 2 ≤ ‖p - WithLp.toLp 2 (y, 0)‖ := by
        have := norm_sub_norm_le p (WithLp.toLp 2 (y, (0 : ℝ)))
        rw [hnorm] at this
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
  simp_rw [poissonExtension_toLp' hz]
  have hmink := MinkowskiIntegral.eLpNorm_integral_le_of_aestronglyMeasurable
    (aestronglyMeasurable_mul_sub (continuous_halfSpacePoissonKernel (E := E) hz)
    hθ)
    (Fact.out : 1 ≤ q)
  refine hmink.trans (le_of_eq ?_)
  have hsec : ∀ y, eLpNorm (fun x ↦ halfSpacePoissonKernel E z y * θ (x - y)) q volume =
      ‖halfSpacePoissonKernel E z y‖ₑ * eLpNorm θ q volume := by
    intro y
    rw [show (fun x ↦ halfSpacePoissonKernel E z y * θ (x - y)) =
      halfSpacePoissonKernel E z y • (θ ∘ fun x ↦ x - y) from rfl, eLpNorm_const_smul,
      eLpNorm_comp_measurePreserving hθ (measurePreserving_sub_right volume y)]
  simp_rw [hsec]
  rw [lintegral_mul_const _ (continuous_halfSpacePoissonKernel hz).measurable.eNorm,
    lintegral_enorm_halfSpacePoissonKernel hz, one_mul]

/-- **Boundary values**: `Θ(·, z) → θ` in `L^q` as `z → 0⁺`, for `1 ≤ q < ∞`. -/
theorem tendsto_poissonExtension (hθ : MemLp θ q volume) (hq : q ≠ ⊤) :
    Filter.Tendsto
      (fun z : ℝ ↦ eLpNorm (fun x ↦ poissonExtension θ (WithLp.toLp 2 (x, z)) - θ x) q volume)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have hq1 : 1 ≤ q := Fact.out
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  have hε2 : 0 < ε / 2 := ENNReal.half_pos hε.ne'
  have htr := tendsto_eLpNorm_comp_sub_sub (μ := volume) hq1 hq hθ
  rw [ENNReal.tendsto_nhds_zero] at htr
  obtain ⟨δ, hδ, hδε⟩ := Metric.eventually_nhds_iff_ball.mp (htr (ε / 2) hε2)
  obtain ⟨B, hB, hPB⟩ := exists_halfSpacePoissonKernel_le_mul_of_le_norm (E := E) hδ
  set C := 2 * eLpNorm θ q volume with hC
  set K := ∫⁻ y, ENNReal.ofReal (B y) with hK
  have hCK : C * K ≠ ⊤ := ENNReal.mul_ne_top
    (ENNReal.mul_ne_top ENNReal.ofNat_ne_top hθ.eLpNorm_ne_top) hB.lintegral_lt_top.ne
  have hlim : Filter.Tendsto (fun z : ℝ ↦ ENNReal.ofReal z * (C * K)) (nhds 0) (nhds 0) := by
    have := ENNReal.Tendsto.mul_const
      (ENNReal.tendsto_ofReal (Filter.tendsto_id (x := nhds (0 : ℝ))))
      (Or.inr hCK)
    simpa using this
  filter_upwards [self_mem_nhdsWithin,
    (ENNReal.tendsto_nhds_zero.1 hlim (ε / 2) hε2).filter_mono nhdsWithin_le_nhds] with z hz hzε
  have hz : 0 < z := hz
  have hrepr : (fun x ↦ poissonExtension θ (WithLp.toLp 2 (x, z)) - θ x) =
      fun x ↦ ∫ y, halfSpacePoissonKernel E z y * (θ (x - y) - θ x) := by
    funext x
    simp_rw [mul_sub]
    rw [poissonExtension_toLp' hz, integral_sub (integrable_halfSpacePoissonKernel_mul_sub hθ hz x)
      ((integrable_halfSpacePoissonKernel hz).mul_const _), integral_mul_const,
      integral_halfSpacePoissonKernel hz,
      one_mul]
  rw [hrepr]
  have hFm : AEStronglyMeasurable (fun p : E × E ↦
      halfSpacePoissonKernel E z p.2 * (θ (p.1 - p.2) - θ p.1)) (volume.prod volume) := by
    simp_rw [mul_sub]
    exact (aestronglyMeasurable_mul_sub (continuous_halfSpacePoissonKernel hz)
      hθ.aestronglyMeasurable).sub
      ((((continuous_halfSpacePoissonKernel hz).comp continuous_snd).aestronglyMeasurable).mul
        (hθ.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst))
  refine (MinkowskiIntegral.eLpNorm_integral_le_of_aestronglyMeasurable hFm hq1).trans ?_
  have hsec : ∀ y, eLpNorm (fun x ↦ halfSpacePoissonKernel E z y * (θ (x - y) - θ x)) q volume ≤
      ε / 2 * ‖halfSpacePoissonKernel E z y‖ₑ + C * ENNReal.ofReal (z * B y) := by
    intro y
    rw [show (fun x ↦ halfSpacePoissonKernel E z y * (θ (x - y) - θ x)) =
      halfSpacePoissonKernel E z y • fun x ↦ θ (x - y) - θ x from rfl, eLpNorm_const_smul]
    by_cases hy : ‖y‖ < δ
    · calc ‖halfSpacePoissonKernel E z y‖ₑ * eLpNorm (fun x ↦ θ (x - y) - θ x) q volume
          ≤ ‖halfSpacePoissonKernel E z y‖ₑ * (ε / 2) := by
            gcongr; exact hδε y (mem_ball_zero_iff.2 hy)
        _ ≤ _ := by rw [mul_comm]; exact le_self_add
    · replace hy := not_lt.1 hy
      have hφ : eLpNorm (fun x ↦ θ (x - y) - θ x) q volume ≤ C :=
        calc eLpNorm (fun x ↦ θ (x - y) - θ x) q volume
            ≤ eLpNorm (fun x ↦ θ (x - y)) q volume + eLpNorm θ q volume :=
              eLpNorm_sub_le (f := fun x ↦ θ (x - y)) hq1
          _ = C := by
            rw [show (fun x ↦ θ (x - y)) = θ ∘ fun x ↦ x - y from rfl,
              eLpNorm_comp_measurePreserving hθ.aestronglyMeasurable
              (measurePreserving_sub_right volume y), hC,
              two_mul]
      have hP : ‖halfSpacePoissonKernel E z y‖ₑ ≤ ENNReal.ofReal (z * B y) := by
        rw [Real.eNorm_of_nonneg (halfSpacePoissonKernel_pos hz y).le]
        exact ENNReal.ofReal_le_ofReal (hPB z hz y hy)
      calc ‖halfSpacePoissonKernel E z y‖ₑ * eLpNorm (fun x ↦ θ (x - y) - θ x) q volume
          ≤ ENNReal.ofReal (z * B y) * C := mul_le_mul' hP hφ
        _ ≤ _ := by rw [mul_comm]; exact le_add_self
  calc ∫⁻ y, eLpNorm (fun x ↦ halfSpacePoissonKernel E z y * (θ (x - y) - θ x)) q volume
      ≤ ∫⁻ y, (ε / 2 * ‖halfSpacePoissonKernel E z y‖ₑ + C * ENNReal.ofReal (z * B y)) :=
        lintegral_mono hsec
    _ = ε / 2 + ENNReal.ofReal z * (C * K) := by
        rw [lintegral_add_left
          ((continuous_halfSpacePoissonKernel hz).measurable.eNorm.const_mul _),
          lintegral_const_mul _ (continuous_halfSpacePoissonKernel hz).measurable.eNorm,
          lintegral_enorm_halfSpacePoissonKernel hz, mul_one, lintegral_const_mul' _ _
          (ENNReal.mul_ne_top ENNReal.ofNat_ne_top hθ.eLpNorm_ne_top)]
        simp_rw [ENNReal.ofReal_mul hz.le]
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hK]
        ring
    _ ≤ ε / 2 + ε / 2 := by gcongr
    _ = ε := ENNReal.add_halves ε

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
