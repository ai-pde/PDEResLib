import PDEResLib.Toolkit.FunctionalAnalysis.Hypocoercivity.Semigroup
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

/-!
# Hypocoercivity mode by mode

For translation-invariant problems (kinetic equations on `𝕋^d` or `ℝ^d` in `x`), the Fourier
transform in `x` decouples the evolution into a family of problems `∂ₜ f̂ = (L - T_ξ) f̂` on a fixed
Hilbert space `H`, indexed by the frequency `ξ`. This file gives

* the decay of one mode with an explicit rate: if the auxiliary constants `C = C_M + γ` and
  `C₁` of the hypocoercivity theorem satisfy `C², C₁² ≤ c λM`, then for `4 ε (β + c) ≤ λm`,
  `4 ε c ≤ 1` and `4 ε k ≤ 1`,

    `‖S t f‖ ≤ √3 e^{-min λm (ε λM) t/3} ‖f‖`;

  the rate is uniform in the mode as long as `λm`, `c`, `k` are, and is proportional to `λM`
  when `λM` is small (on `ℝ^d`, `λM(ξ) ≍ |ξ|²/(1 + |ξ|²)` and `C(ξ)², C₁(ξ)² ≲ λM(ξ)`);
* the assembly: a uniformly bounded family of semigroups `S ξ` on `H` gives the diagonal
  semigroup `(S t x)(ξ) = S ξ t (x ξ)` on `ℓ²(ι; H)` (`ι = ℤ^d` for the torus, through Parseval),
  and mode-wise decay gives decay on `ℓ²(ι; H)`, for the data supported on the modes where it
  holds (on the torus: all modes but `ξ = 0`, or all modes after removing the conserved
  quantities).

## Main definitions

* `lp.diagonal A`: the diagonal operator `(xᵢ) ↦ (Aᵢ xᵢ)` on `ℓ²(ι; H)`;
* `C0Semigroup.diagonal S hS`: the diagonal semigroup on `ℓ²(ι; H)` of a uniformly bounded family.

## Main results

* `C0Semigroup.norm_apply_le_of_hypocoercive_compensator_of_sq_le`: one mode, explicit rate;
* `C0Semigroup.diagonal_apply`, `C0Semigroup.diagonal_isBound`: the diagonal semigroup;
* `C0Semigroup.norm_diagonal_apply_le`: mode-wise decay on the support of the data gives decay in
  `ℓ²(ι; H)`;
* `lintegral_enorm_sq_le_of_le_exp`: on `ℝ^d`, mode-wise decay at rate `c |ξ|²/(1 + |ξ|²)` and a
  bound on the data near `ξ = 0` give `∫ ‖g‖² ≤ C² M² (π/(c t))^{d/2} + C² e^{-c t} ∫ ‖f‖²`.

## Implementation notes

On `ℝ^d` the pointwise-in-`ξ` estimate is the per-mode theorem with `λM = λM(ξ)`; the algebraic
decay is stated for arbitrary functions of `ξ` (the Fourier transforms of the solution and of the
data), so it applies to any realization of the Fourier transform of `L²(ℝ^d; H)`. The generator
of the diagonal semigroup (mode by mode) is not identified here.

## References

* J. Dolbeault, C. Mouhot, C. Schmeiser, *Hypocoercivity for linear kinetic equations conserving
  mass*, Trans. Amer. Math. Soc. 367 (2015) 3807–3828, §1.4 and §3.
* E. Bouin, J. Dolbeault, S. Mischler, C. Mouhot, C. Schmeiser, *Hypocoercivity without
  confinement*, Pure Appl. Anal. 2 (2020) 203–232 (mode-by-mode estimates on `ℝ^d`).
-/

open Set Filter Topology
open scoped InnerProductSpace

/-! ### One mode with an explicit rate -/

namespace C0Semigroup

section Mode

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [NormedSpace ℝ H] [IsScalarTower ℝ 𝕜 H] [CompleteSpace H]

/-- **Hypocoercive decay with an explicit rate.** Under the hypotheses of
`norm_apply_le_of_hypocoercive_compensator`, if `(C_M + γ)² ≤ c λM` and `C₁² ≤ c λM` with
`c, λM > 0`, then for `ε > 0` with `4 ε (β + c) ≤ λm`, `4 ε c ≤ 1` and `4 ε k ≤ 1`,
`‖S t f‖ ≤ √3 e^{-(min λm (ε λM)/3) t} ‖f‖`. -/
theorem norm_apply_le_of_hypocoercive_compensator_of_sq_le (S : C0Semigroup 𝕜 H)
    {C : Submodule 𝕜 H} (hC : S.generator.HasCore C) {L T : H →ₗ.[𝕜] H} {U : Submodule 𝕜 H}
    [U.HasOrthogonalProjection] {A K : H →L[𝕜] H} {k β γ lM : ℝ}
    (hA : T.IsHypocoerciveCompensator U U.orthogonalSeminorm A K k β γ lM)
    (hskew : ∀ u v : T.domain, ⟪T u, (v : H)⟫_𝕜 = -⟪(u : H), T v⟫_𝕜)
    (hCL : C ≤ L.domain) (hCT : C ≤ T.domain) (hCP : ∀ x ∈ C, U.starProjection x ∈ T.domain)
    (hgen : ∀ (x : S.generator.domain) (hL : (x : H) ∈ L.domain) (hT : (x : H) ∈ T.domain),
      (x : H) ∈ C → S.generator x = L ⟨x, hL⟩ - T ⟨x, hT⟩)
    (hPL : ∀ x : L.domain, U.starProjection (L x) = 0) (D : H → ℝ)
    {lm C₁ CM c ε : ℝ}
    (hdiss : ∀ x : L.domain, D x ≤ -RCLike.re ⟪L x, (x : H)⟫_𝕜)
    (hmicro : ∀ x : L.domain, lm * ‖(x : H) - U.starProjection x‖ ^ 2 ≤ D x)
    (hγ : 0 ≤ γ) (hC₁ : 0 ≤ C₁) (hCM : 0 ≤ CM) (haux : ∀ (x : L.domain) (hT : (x : H) ∈ T.domain)
      (hP : U.starProjection x ∈ T.domain),
      ‖A (L x - (T ⟨x, hT⟩ - T ⟨U.starProjection x, hP⟩))‖ +
        ‖(K + ContinuousLinearMap.adjoint K) (T ⟨x, hT⟩ - T ⟨U.starProjection x, hP⟩)‖ ≤
          C₁ * √(D x) + CM * ‖(x : H) - U.starProjection x‖)
    (hk : 0 ≤ k) (hβ : 0 ≤ β) (hlM : 0 < lM) (hc : 0 < c)
    (hCc : (CM + γ) ^ 2 ≤ c * lM) (hC₁c : C₁ ^ 2 ≤ c * lM) (hε : 0 < ε)
    (hε₁ : 4 * ε * (β + c) ≤ lm) (hε₂ : 4 * ε * k ≤ 1) (hε₃ : 4 * ε * c ≤ 1) {t : ℝ}
    (ht : 0 ≤ t) (f : H) :
    ‖S t f‖ ≤ √3 * Real.exp (-(min lm (ε * lM) / 3) * t) * ‖f‖ := by
  set C' := CM + γ
  have hC' : 0 ≤ C' := by positivity
  set δ := √(lM / c) / 2
  have hs : 0 < √(lM / c) := Real.sqrt_pos.2 (div_pos hlM hc)
  have hδ : 0 < δ := by positivity
  have hs2 : √(lM / c) ^ 2 = lM / c := Real.sq_sqrt (div_pos hlM hc).le
  -- `Z δ ≤ λM/2` and `Z ≤ 2 c δ` for `Z = C'`, `C₁`
  have hbd : ∀ Z : ℝ, 0 ≤ Z → Z ^ 2 ≤ c * lM → Z * δ ≤ lM / 2 ∧ Z ≤ 2 * c * δ := by
    intro Z hZ hZc
    have hcs : c * √(lM / c) ^ 2 = lM := by rw [hs2]; field_simp
    constructor
    · refine (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 ?_
      have : (Z * δ) ^ 2 = Z ^ 2 * √(lM / c) ^ 2 / 4 := by simp only [δ]; ring
      rw [this, div_pow]
      nlinarith [mul_le_mul_of_nonneg_right hZc (sq_nonneg (√(lM / c)))]
    · refine (pow_le_pow_iff_left₀ hZ (by positivity) two_ne_zero).1 ?_
      have : (2 * c * δ) ^ 2 = c * (c * √(lM / c) ^ 2) := by simp only [δ]; ring
      rw [this, hcs]
      exact hZc
  obtain ⟨h1, h2⟩ := hbd C' hC' hCc
  obtain ⟨h1', h2'⟩ := hbd C₁ hC₁ hC₁c
  have hlm : 0 ≤ lm := le_trans (by positivity) hε₁
  have hq : C' / (2 * δ) ≤ c := by rw [div_le_iff₀ (by positivity)]; linarith
  have hq' : ε * C₁ / (2 * δ) ≤ ε * c := by
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (by rw [div_le_iff₀ (by positivity)]; linarith) hε.le
  have hεC₁ : ε * C₁ ≤ 2 * δ := by
    have := mul_le_mul_of_nonneg_left h2' hε.le
    nlinarith
  set m := min lm (ε * lM)
  have hm0 : 0 ≤ m := le_min hlm (by positivity)
  have hκ₁ : m / 2 ≤ lm * (1 - ε * C₁ / (2 * δ)) - ε * (β + C' / (2 * δ)) := by
    have e1 := mul_le_mul_of_nonneg_left hq hε.le
    have e2 := mul_le_mul_of_nonneg_left hq' hlm
    have := min_le_left lm (ε * lM)
    nlinarith
  have hκ₂ : m / 2 ≤ ε * (lM - C' * δ / 2 - C₁ * δ / 2) := by
    have := min_le_right lm (ε * lM)
    nlinarith
  have h := S.norm_apply_le_of_hypocoercive_compensator hC hA hskew hCL hCT hCP hgen hPL D hdiss
    hmicro hγ hC₁ hCM haux hk hlm hε.le (by linarith) hδ hδ hεC₁ (by positivity) hκ₁ hκ₂ ht f
  refine h.trans (mul_le_mul_of_nonneg_right (mul_le_mul ?_ ?_ (Real.exp_pos _).le
    (Real.sqrt_nonneg _)) (norm_nonneg _))
  · refine Real.sqrt_le_sqrt ?_
    rw [div_le_iff₀ (by linarith)]
    linarith
  · refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right ?_ ht)
    rw [neg_le_neg_iff, le_div_iff₀ (by nlinarith [mul_nonneg hε.le hk])]
    nlinarith

end Mode

end C0Semigroup

/-! ### Diagonal operators on `ℓ²(ι; H)` -/

section Diagonal

variable {ι 𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [NormedSpace 𝕜 H]

/-- `‖x‖² = Σᵢ ‖xᵢ‖²` in `ℓ²(ι; H)`. -/
private theorem hasSum_sq_norm_lp (x : lp (fun _ : ι ↦ H) 2) :
    HasSum (fun i ↦ ‖x i‖ ^ 2) (‖x‖ ^ 2) := by
  have h := lp.hasSum_norm (p := 2) (by norm_num) x
  simpa [Real.rpow_two] using h

/-- Mode-wise bounds give bounds in `ℓ²(ι; H)`. -/
private theorem norm_le_of_forall_norm_le {x y : lp (fun _ : ι ↦ H) 2} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ i, ‖y i‖ ≤ c * ‖x i‖) : ‖y‖ ≤ c * ‖x‖ := by
  have hle : ‖y‖ ^ 2 ≤ (c * ‖x‖) ^ 2 := by
    rw [mul_pow]
    refine hasSum_le (fun i ↦ ?_) (hasSum_sq_norm_lp y) ((hasSum_sq_norm_lp x).mul_left (c ^ 2))
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (h i) 2
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 hle

/-- A uniformly bounded diagonal family maps `ℓ²` to `ℓ²`. -/
private theorem memℓp_diag (A : ι → H →L[𝕜] H) {C : ℝ} (hA : ∀ i, ‖A i‖ ≤ C)
    (x : lp (fun _ : ι ↦ H) 2) : Memℓp (fun i ↦ A i (x i)) 2 := by
  refine memℓp_gen ?_
  have hs : Summable fun i ↦ C ^ 2 * ‖x i‖ ^ 2 := ((hasSum_sq_norm_lp x).summable).mul_left _
  refine hs.of_nonneg_of_le (fun i ↦ by positivity) fun i ↦ ?_
  have h1 : ‖A i (x i)‖ ≤ C * ‖x i‖ :=
    ((A i).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hA i) (norm_nonneg _))
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) h1 2

/-- The diagonal operator `(xᵢ) ↦ (Aᵢ xᵢ)` on `ℓ²(ι; H)`, for `‖Aᵢ‖ ≤ C`. -/
noncomputable def lp.diagonal (A : ι → H →L[𝕜] H) {C : ℝ} (hC : 0 ≤ C) (hA : ∀ i, ‖A i‖ ≤ C) :
    lp (fun _ : ι ↦ H) 2 →L[𝕜] lp (fun _ : ι ↦ H) 2 :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ ⟨fun i ↦ A i (x i), memℓp_diag A hA x⟩
      map_add' := fun x y ↦ by
        ext i
        change A i ((x + y : lp (fun _ : ι ↦ H) 2) i) = A i (x i) + A i (y i)
        rw [FunLike.coe_add, Pi.add_apply, map_add]
      map_smul' := fun c x ↦ by
        ext i
        change A i ((c • x : lp (fun _ : ι ↦ H) 2) i) = c • A i (x i)
        rw [FunLike.coe_smul, Pi.smul_apply, map_smul] }
    C fun x ↦ norm_le_of_forall_norm_le hC fun i ↦
      ((A i).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hA i) (norm_nonneg _))

/-- The diagonal operator acts by `A i` on the `i`-th component. -/
@[simp] theorem lp.diagonal_apply (A : ι → H →L[𝕜] H) {C : ℝ} (hC : 0 ≤ C) (hA : ∀ i, ‖A i‖ ≤ C)
    (x : lp (fun _ : ι ↦ H) 2) (i : ι) : lp.diagonal A hC hA x i = A i (x i) :=
  rfl

/-- `‖lp.diagonal A‖ ≤ C`. -/
theorem lp.norm_diagonal_le (A : ι → H →L[𝕜] H) {C : ℝ} (hC : 0 ≤ C) (hA : ∀ i, ‖A i‖ ≤ C) :
    ‖lp.diagonal A hC hA‖ ≤ C :=
  LinearMap.mkContinuous_norm_le _ hC _

end Diagonal

/-! ### The diagonal semigroup -/

namespace C0Semigroup

section Assembly

variable {ι 𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [NormedSpace 𝕜 H]
  (S : ι → C0Semigroup 𝕜 H) {M ω : ℝ} (hS : ∀ i, (S i).IsBound M ω)

include hS in
/-- The uniform bound of the mode operators at time `max t 0`. -/
private theorem norm_mode_le (t : ℝ) (i : ι) :
    ‖S i (max t 0)‖ ≤ max 0 (M * Real.exp (ω * max t 0)) :=
  (hS i _ (le_max_right _ _)).trans (le_max_right _ _)

/-- The diagonal operators `x ↦ (S i (max t 0) (x i))ᵢ`. -/
private noncomputable def diagonalOp (t : ℝ) : lp (fun _ : ι ↦ H) 2 →L[𝕜] lp (fun _ : ι ↦ H) 2 :=
  lp.diagonal (fun i ↦ S i (max t 0)) (le_max_left _ _) (norm_mode_le S hS t)

/-- For `t ≥ 0`, the diagonal operator acts by `S i t` on the `i`-th component. -/
private theorem diagonalOp_apply {t : ℝ} (ht : 0 ≤ t) (x : lp (fun _ : ι ↦ H) 2) (i : ι) :
    diagonalOp S hS t x i = S i t (x i) := by
  rw [diagonalOp, lp.diagonal_apply, max_eq_left ht]

/-- The diagonal operators are strongly continuous on `[0, ∞)`. -/
private theorem continuousOn_diagonalOp (x : lp (fun _ : ι ↦ H) 2) :
    ContinuousOn (fun t ↦ diagonalOp S hS t x) (Ici 0) := by
  intro t₀ ht₀
  rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
  set b := max 0 (M * Real.exp (|ω| * (t₀ + 1)))
  have hb : 0 ≤ b := le_max_left _ _
  have hx : Summable fun i ↦ ‖x i‖ ^ 2 := (hasSum_sq_norm_lp x).summable
  -- `‖S t x - S t₀ x‖² = Σᵢ ‖S i t xᵢ - S i t₀ xᵢ‖²` tends to `0` by dominated convergence
  have hT : Tendsto (fun t ↦ ∑' i, ‖S i t (x i) - S i t₀ (x i)‖ ^ 2) (𝓝[Ici 0] t₀)
      (𝓝 (∑' _ : ι, (0 : ℝ))) := by
    refine tendsto_tsum_of_dominated_convergence (bound := fun i ↦ (2 * b * ‖x i‖) ^ 2)
      (hx.mul_left (4 * b ^ 2) |>.congr fun i ↦ by ring) (fun i ↦ ?_) ?_
    · have hc := ((S i).continuousOn_apply (x i)) t₀ ht₀
      simpa using (tendsto_iff_norm_sub_tendsto_zero.1 hc).pow 2
    · have hev : ∀ᶠ t in 𝓝[Ici 0] t₀, t < t₀ + 1 :=
        nhdsWithin_le_nhds (Iio_mem_nhds (by linarith))
      filter_upwards [hev, self_mem_nhdsWithin] with t ht1 (ht : 0 ≤ t) i
      rw [norm_pow, norm_norm]
      refine pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans ?_) 2
      have hle : ∀ s, 0 ≤ s → s ≤ t₀ + 1 → ‖S i s (x i)‖ ≤ b * ‖x i‖ := fun s hs hs1 ↦ by
        refine ((S i s).le_opNorm _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
        refine (hS i s hs).trans (le_max_of_le_right (mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.2 ?_) (hS i).nonneg))
        calc ω * s ≤ |ω| * s := mul_le_mul_of_nonneg_right (le_abs_self ω) hs
          _ ≤ |ω| * (t₀ + 1) := mul_le_mul_of_nonneg_left hs1 (abs_nonneg ω)
      have e1 := hle t ht ht1.le
      have e2 := hle t₀ ht₀ (by linarith)
      linarith
  rw [tsum_zero] at hT
  have hsq : Tendsto (fun t ↦ ‖diagonalOp S hS t x - diagonalOp S hS t₀ x‖ ^ 2) (𝓝[Ici 0] t₀)
      (𝓝 0) := by
    refine hT.congr' (eventually_nhdsWithin_of_forall fun t (ht : 0 ≤ t) ↦ ?_)
    refine ((hasSum_sq_norm_lp (diagonalOp S hS t x - diagonalOp S hS t₀ x)).tsum_eq.symm.trans
      ?_).symm
    congr 1
    ext1 i
    rw [FunLike.coe_sub, Pi.sub_apply, diagonalOp_apply S hS ht, diagonalOp_apply S hS ht₀]
  simpa [Real.sqrt_sq (norm_nonneg _)] using hsq.sqrt

/-- **The diagonal semigroup** `(S t x)(i) = S i t (x i)` on `ℓ²(ι; H)` of a uniformly bounded
family of semigroups on `H`. -/
noncomputable def diagonal : C0Semigroup 𝕜 (lp (fun _ : ι ↦ H) 2) where
  toFun := diagonalOp S hS
  map_zero' := by
    ext x i
    rw [diagonalOp_apply S hS le_rfl, (S i).map_zero_apply]
    rfl
  map_add' s t hs ht := by
    ext x i
    change diagonalOp S hS (s + t) x i = diagonalOp S hS s (diagonalOp S hS t x) i
    rw [diagonalOp_apply S hS (add_nonneg hs ht), (S i).map_add_apply hs ht,
      diagonalOp_apply S hS hs, diagonalOp_apply S hS ht]
  continuousOn_apply' := continuousOn_diagonalOp S hS

/-- The modes of the diagonal semigroup. -/
theorem diagonal_apply {t : ℝ} (ht : 0 ≤ t) (x : lp (fun _ : ι ↦ H) 2) (i : ι) :
    diagonal S hS t x i = S i t (x i) :=
  diagonalOp_apply S hS ht x i

/-- **Mode-wise decay gives decay in `ℓ²(ι; H)`.** If `‖S i t (x i)‖ ≤ c ‖x i‖` for every mode
`i` (for instance `c = √3 e^{-r t}` on the modes where the hypocoercive estimate holds, and `x`
vanishing on the others), then `‖S t x‖ ≤ c ‖x‖`. -/
theorem norm_diagonal_apply_le {t c : ℝ} (ht : 0 ≤ t) (hc : 0 ≤ c) (x : lp (fun _ : ι ↦ H) 2)
    (h : ∀ i, ‖S i t (x i)‖ ≤ c * ‖x i‖) : ‖diagonal S hS t x‖ ≤ c * ‖x‖ :=
  norm_le_of_forall_norm_le hc fun i ↦ by rw [diagonal_apply S hS ht]; exact h i

/-- The diagonal semigroup inherits the uniform bound of its modes; with uniformly decaying modes
(`ω = -r < 0`, e.g. the torus after removing the conserved quantities) it decays. -/
theorem diagonal_isBound : (diagonal S hS).IsBound (max 0 M) ω := fun t ht ↦
  ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦
    norm_diagonal_apply_le S hS ht (by positivity) x fun i ↦
      ((hS i).norm_apply_le ht (x i)).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le) (norm_nonneg _))

end Assembly

end C0Semigroup

/-! ### Algebraic decay on `ℝ^d` -/

section WholeSpace

open MeasureTheory

variable {V E F : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [NormedAddCommGroup E] [NormedAddCommGroup F]

/-- **Algebraic decay from mode-wise decay on `ℝ^d`.** If `‖g ξ‖ ≤ C e^{-c t |ξ|²/(1 + |ξ|²)} ‖f ξ‖`
for every frequency `ξ` (the per-mode hypocoercive estimate with `λM(ξ) ≍ |ξ|²/(1 + |ξ|²)`, `g`
the evolved and `f` the initial Fourier transform) and `‖f ξ‖ ≤ M` for `|ξ| ≤ 1`, then

  `∫ ‖g‖² ≤ C² M² (π/(c t))^{d/2} + C² e^{-c t} ∫ ‖f‖²`,   `d = dim V`,

i.e. `‖g‖_{L²} ≲ M t^{-d/4} + e^{-c t/2} ‖f‖_{L²}` (Plancherel turns this into
`‖S t f‖_{L²} ≲ ‖f̂‖_{L^∞} t^{-d/4} + e^{-c t/2} ‖f‖_{L²}`). -/
theorem lintegral_enorm_sq_le_of_le_exp {f : V → E} {g : V → F} {C c M t : ℝ} (hc : 0 < c)
    (ht : 0 < t) (hg : ∀ ξ, ‖g ξ‖ ≤ C * Real.exp (-(c * t * (‖ξ‖ ^ 2 / (1 + ‖ξ‖ ^ 2)))) * ‖f ξ‖)
    (hM : ∀ ξ, ‖ξ‖ ≤ 1 → ‖f ξ‖ ≤ M) :
    ∫⁻ ξ, ‖g ξ‖ₑ ^ 2 ≤ ENNReal.ofReal (C ^ 2 * M ^ 2 * (Real.pi / (c * t)) ^
        (Module.finrank ℝ V / 2 : ℝ)) +
      ENNReal.ofReal (C ^ 2 * Real.exp (-(c * t))) * ∫⁻ ξ, ‖f ξ‖ₑ ^ 2 := by
  have hct : 0 < c * t := mul_pos hc ht
  -- the pointwise bound
  have hpt : ∀ ξ, ‖g ξ‖ₑ ^ 2 ≤ ENNReal.ofReal (C ^ 2 * M ^ 2 * Real.exp (-(c * t) * ‖ξ‖ ^ 2)) +
      ENNReal.ofReal (C ^ 2 * Real.exp (-(c * t))) * ‖f ξ‖ₑ ^ 2 := by
    intro ξ
    set r := ‖ξ‖
    set ρ := r ^ 2 / (1 + r ^ 2)
    have h1r : 0 < 1 + r ^ 2 := by positivity
    have hg2 : ‖g ξ‖ ^ 2 ≤ C ^ 2 * Real.exp (-(2 * (c * t * ρ))) * ‖f ξ‖ ^ 2 := by
      have h := pow_le_pow_left₀ (norm_nonneg _) (hg ξ) 2
      have he : Real.exp (-(c * t * ρ)) ^ 2 = Real.exp (-(2 * (c * t * ρ))) := by
        rw [← Real.exp_natCast_mul]; ring_nf
      calc ‖g ξ‖ ^ 2 ≤ (C * Real.exp (-(c * t * ρ)) * ‖f ξ‖) ^ 2 := h
        _ = C ^ 2 * Real.exp (-(2 * (c * t * ρ))) * ‖f ξ‖ ^ 2 := by rw [← he]; ring
    have hreal : ‖g ξ‖ ^ 2 ≤ C ^ 2 * M ^ 2 * Real.exp (-(c * t) * r ^ 2) +
        C ^ 2 * Real.exp (-(c * t)) * ‖f ξ‖ ^ 2 := by
      have hA : 0 ≤ C ^ 2 * M ^ 2 * Real.exp (-(c * t) * r ^ 2) := by positivity
      have hB : 0 ≤ C ^ 2 * Real.exp (-(c * t)) * ‖f ξ‖ ^ 2 := by positivity
      rcases le_or_gt r 1 with hr | hr
      · -- low frequencies: `ρ ≥ r²/2`
        have hr0 : 0 ≤ r := norm_nonneg _
        have hr2 : r ^ 2 ≤ 1 := by nlinarith
        have hρ : r ^ 2 / 2 ≤ ρ := by
          rw [div_le_div_iff₀ two_pos h1r]
          nlinarith [mul_le_mul_of_nonneg_left hr2 (sq_nonneg r)]
        have hf : ‖f ξ‖ ^ 2 ≤ M ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (hM ξ hr) 2
        have he : Real.exp (-(2 * (c * t * ρ))) ≤ Real.exp (-(c * t) * r ^ 2) :=
          Real.exp_le_exp.2 (by nlinarith)
        calc ‖g ξ‖ ^ 2 ≤ C ^ 2 * Real.exp (-(2 * (c * t * ρ))) * ‖f ξ‖ ^ 2 := hg2
          _ ≤ C ^ 2 * Real.exp (-(c * t) * r ^ 2) * M ^ 2 := by gcongr
          _ ≤ _ := by linarith
      · -- high frequencies: `ρ ≥ ½`
        have hρ : 1 / 2 ≤ ρ := by
          rw [div_le_div_iff₀ two_pos h1r]; nlinarith
        have he : Real.exp (-(2 * (c * t * ρ))) ≤ Real.exp (-(c * t)) :=
          Real.exp_le_exp.2 (by nlinarith)
        calc ‖g ξ‖ ^ 2 ≤ C ^ 2 * Real.exp (-(2 * (c * t * ρ))) * ‖f ξ‖ ^ 2 := hg2
          _ ≤ C ^ 2 * Real.exp (-(c * t)) * ‖f ξ‖ ^ 2 := by gcongr
          _ ≤ _ := by linarith
    rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
      ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal hreal
  -- integrate
  have hmeas : Measurable fun ξ : V ↦
      ENNReal.ofReal (C ^ 2 * M ^ 2 * Real.exp (-(c * t) * ‖ξ‖ ^ 2)) := by fun_prop
  have hgauss : ∫ ξ : V, C ^ 2 * M ^ 2 * Real.exp (-(c * t) * ‖ξ‖ ^ 2) =
      C ^ 2 * M ^ 2 * (Real.pi / (c * t)) ^ (Module.finrank ℝ V / 2 : ℝ) := by
    rw [integral_const_mul, GaussianFourier.integral_rexp_neg_mul_sq_norm hct]
  have hint : Integrable fun ξ : V ↦ Real.exp (-(c * t) * ‖ξ‖ ^ 2) := by
    refine Integrable.of_integral_ne_zero ?_
    rw [GaussianFourier.integral_rexp_neg_mul_sq_norm hct]
    exact (Real.rpow_pos_of_pos (div_pos Real.pi_pos hct) _).ne'
  have hfirst : ∫⁻ ξ : V, ENNReal.ofReal (C ^ 2 * M ^ 2 * Real.exp (-(c * t) * ‖ξ‖ ^ 2)) =
      ENNReal.ofReal (C ^ 2 * M ^ 2 * (Real.pi / (c * t)) ^ (Module.finrank ℝ V / 2 : ℝ)) := by
    rw [← hgauss]
    exact (ofReal_integral_eq_lintegral_ofReal (hint.const_mul _)
      (Filter.Eventually.of_forall fun ξ ↦ by positivity)).symm
  calc ∫⁻ ξ, ‖g ξ‖ₑ ^ 2 ≤ ∫⁻ ξ, (ENNReal.ofReal (C ^ 2 * M ^ 2 *
        Real.exp (-(c * t) * ‖ξ‖ ^ 2)) + ENNReal.ofReal (C ^ 2 * Real.exp (-(c * t))) *
          ‖f ξ‖ₑ ^ 2) := lintegral_mono hpt
    _ = _ := by
      rw [lintegral_add_left hmeas, hfirst, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

end WholeSpace
