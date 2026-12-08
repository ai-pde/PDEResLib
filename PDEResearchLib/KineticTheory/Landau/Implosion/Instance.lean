import PDEResearchLib.KineticTheory.Landau.Implosion.Parameters
import PDEResearchLib.KineticTheory.Landau.Implosion.CollisionEnergy.Lemma54
import PDEResearchLib.KineticTheory.Landau.GammaContinuity
import PDEResearchLib.KineticTheory.Landau.CoercivityDensity
import PDEResearchLib.KineticTheory.Implosion.CrossTerms.Main

/-!
# The Landau operator as an instance of the kinetic implosion framework

BCGJVY = Bedrossian–Chen–Gualdani–Ji–Vicol–Yang, arXiv 2602.05981.

`landau γ hγ hc ht : CollisionOperator` is the Landau operator `Landau.collision γ` (pde_ai's
kernel `|z|^{γ+2}(I − ẑ⊗ẑ)`; BCGJVY's kernel carries an extra `(8π)⁻¹`, absorbed into the Knudsen
number, see `Statement.lean`) with

* `γ` the homogeneity exponent and `gain = γ + 2` (BCGJVY (5.7)–(5.8));
* `dissNormSq = landauDissNormSq γ`, Guo's σ-norm at the reference Gaussian `µ` (BCGJVY (2.28)
  with `C̄_s = 1`, `Ū = 0`):
  `‖g‖²_{σ,µ} = ∫ A[µ]∇g·∇g + κ₂² A[µ v⊗v] g²`, `κ₂ = 5/6`. Since `Φ(z) z = 0`,
  `A[µ w⊗w](v) = ⟪A[µ](v) v, v⟫` (`inner_kernel_sub_self`), which is the form used here (and is
  Guo's `σ^{ij} v_i v_j` term).

## Status of the fields

| Field | Source | Status |
|---|---|---|
| `smul_left`, `smul_right` | `Landau.collision_const_mul` | proved |
| `dilation` | `Landau.collision_comp_smul` | proved |
| `translation` | `Landau.collision_comp_add_right` | proved |
| `maxwellian_self` | `Landau.collision_maxwellian_self` | proved |
| `dissNormSq_smul` | `Landau.gradient_const_mul`, `Landau.diffMatrix_smul_right` | proved |
| `schwartz`, `add_left`, `add_right`, `rotation` | generic Landau | proved |
| `schwartz_continuous` (2026-11-16) | `collision_schwartz_seminorm_le` | proved |
| `gamma_continuous` (2026-11-17) | `gammaWeighted_seminorm_le` | proved |
| `mass`, `conservation` | generic Landau | proved |
| `dissNormSq_lt_top`, `dissNorm_add_le` (on Schwartz functions) | Guo | proved |
| `gain_le_dissNormSq`, `dissNormSq_le_H1` | Guo, BCGJVY Cor. 5.3 | proved |
| `coercive` | Guo / BCGJVY Lemma 6.4 at `µ` | hypothesis `LandauCoercive γ` |
| `trilinear` | Guo, Thm. 3 / BCGJVY Lemma 5.4 at `µ` | hypothesis `LandauTrilinear γ` |

The coercivity and trilinear hypotheses are to be discharged by the generic files
`KineticTheory/Equations/Landau/{Coercivity,Trilinear}.lean` (being written; not imported here).

`kappa2`, `landauDissNormSq`, `landauDissNormSq_smul`, `landauDiss_integrand_ge` are defined in
`CollisionEnergy/LocalMaxwellian.lean` (upstream of this file, which imports the Schwartz-level
§5 material up to Lemma 5.4, `CollisionEnergy/Lemma54.lean`); `exists_trilinear_schwartz` is
Lemma 5.4 at `c = 1`, `u = 0` (`Nloc_le`).

`landau_transportAdmissible`: the transport condition (BCGJVY Lemma 6.1) holds for every admissible
`(γ, r)` (proved).
-/

open MeasureTheory Real
open scoped RealInnerProductSpace ENNReal SchwartzMap

noncomputable section

namespace KineticTheory.Landau.Implosion

open KineticTheory.Implosion
open PDEResLib (bracket bracket_rpow_le_one_add_norm one_add_norm_rpow_le_bracket)


/-! ### Generic Landau facts on Schwartz functions -/

variable {γ : ℝ}

/-! ### Upper bounds for the σ-norm at `µ` -/

/-- The pointwise bound of the σ-integrand: `⟪A[µ]ξ, ξ⟫ + κ₂²⟪A[µ]v, v⟫ a² ≤
C ⟨v⟩^{γ+2}(a² + |ξ|²)`. -/
theorem landauDiss_integrand_le (hγ : 0 ≤ γ) : ∃ C : ℝ, 0 < C ∧ ∀ (v ξ : Vel 3) (a : ℝ),
    ⟪diffMatrix γ mu v ξ, ξ⟫ + kappa2 ^ 2 * ⟪diffMatrix γ mu v v, v⟫ * a ^ 2 ≤
      C * (bracket v ^ (γ + 2) * (a ^ 2 + ‖ξ‖ ^ 2)) := by
  obtain ⟨C₀, hC₀, h⟩ := exists_inner_diffMatrix_maxwellian_le (d := 3) hγ (θ := 3 / 5)
    (by norm_num)
  refine ⟨C₀ * (1 + kappa2 ^ 2) * 2 ^ ((γ + 2) / 2), by positivity, fun v ξ a => ?_⟩
  obtain ⟨h1, h2⟩ := h v ξ
  have hk : 0 ≤ kappa2 ^ 2 := sq_nonneg _
  have hw := one_add_norm_rpow_le_bracket (p := γ + 2) (by linarith) v
  have hv : 0 ≤ (1 + ‖v‖) ^ (γ + 2) := by positivity
  have h2' : kappa2 ^ 2 * ⟪diffMatrix γ mu v v, v⟫ * a ^ 2 ≤
      kappa2 ^ 2 * (C₀ * (1 + ‖v‖) ^ (γ + 2)) * a ^ 2 := by
    gcongr; exact h2
  have hS : 0 ≤ a ^ 2 + ‖ξ‖ ^ 2 := by positivity
  calc ⟪diffMatrix γ mu v ξ, ξ⟫ + kappa2 ^ 2 * ⟪diffMatrix γ mu v v, v⟫ * a ^ 2
      ≤ C₀ * (1 + ‖v‖) ^ (γ + 2) * ‖ξ‖ ^ 2 +
          kappa2 ^ 2 * (C₀ * (1 + ‖v‖) ^ (γ + 2)) * a ^ 2 := add_le_add h1 h2'
    _ ≤ C₀ * (1 + kappa2 ^ 2) * ((1 + ‖v‖) ^ (γ + 2) * (a ^ 2 + ‖ξ‖ ^ 2)) := by
        nlinarith [mul_nonneg (mul_nonneg hC₀.le hv) (sq_nonneg a),
          mul_nonneg (mul_nonneg hC₀.le hv) (sq_nonneg ‖ξ‖),
          mul_nonneg (mul_nonneg (mul_nonneg hk hC₀.le) hv) (sq_nonneg ‖ξ‖)]
    _ ≤ C₀ * (1 + kappa2 ^ 2) * (2 ^ ((γ + 2) / 2) * bracket v ^ (γ + 2) * (a ^ 2 + ‖ξ‖ ^ 2)) := by
        gcongr
    _ = _ := by ring

/-- The σ-norm at `µ` is dominated by the weighted `H¹` norm, for every `g` (pointwise). -/
theorem landauDissNormSq_le_H1' (hγ : 0 ≤ γ) : ∃ C : ℝ, 0 < C ∧ ∀ g : Vel 3 → ℝ,
    landauDissNormSq γ g ≤ ENNReal.ofReal C *
      ∫⁻ v, ENNReal.ofReal (bracket v ^ (γ + 2) * (g v ^ 2 + ‖fderiv ℝ g v‖ ^ 2)) := by
  obtain ⟨C, hC, h⟩ := landauDiss_integrand_le hγ
  refine ⟨C, hC, fun g => ?_⟩
  unfold landauDissNormSq
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun v => ?_
  rw [← ENNReal.ofReal_mul hC.le]
  refine ENNReal.ofReal_le_ofReal ?_
  have hg : ‖gradient g v‖ = ‖fderiv ℝ g v‖ := by rw [gradient, LinearIsometryEquiv.norm_map]
  simpa only [hg] using h v (gradient g v) (g v)


/-- `Q(𝓢, 𝓢) ⊂ 𝓢`: `A[f] = Φ * f` is smooth with polynomially bounded derivatives and
`Q(f, g) = A[f] : ∇²g − (∇·b[f]) g`. -/
theorem collision_schwartz (hγ : 0 ≤ γ) {f g : Vel 3 → ℝ} (hf : IsSchwartzFn f)
    (hg : IsSchwartzFn g) : IsSchwartzFn (collision γ f g) := by
  obtain ⟨φ, rfl⟩ := hf
  obtain ⟨ψ, rfl⟩ := hg
  exact exists_schwartz_collision hγ φ ψ

/-- **Continuity of `Q` on `𝓢 × 𝓢`** (seminorm form; the field
`CollisionOperator.schwartz_continuous`). From `Landau.collision_schwartz_seminorm_le`
(`SchwartzContinuity.lean`): `Q(f, g) = tr ∇(A[f]∇g − g b[f])` with the explicit derivative bounds
of `A[f] = Φ * f`, `b[f] = (∇·Φ) * f` in terms of Schwartz seminorms of `f`. -/
theorem collision_schwartz_continuous (hγ : 0 ≤ γ) : ∀ k n : ℕ,
    ∃ (s : Finset (ℕ × ℕ)) (C : ℝ), 0 ≤ C ∧
    ∀ (f g : 𝓢(Vel 3, ℝ)) (v : Vel 3), ‖v‖ ^ k * ‖iteratedFDeriv ℝ n (collision γ f g) v‖ ≤
      C * (s.sup (schwartzSeminormFamily ℝ (Vel 3) ℝ)) f *
        (s.sup (schwartzSeminormFamily ℝ (Vel 3) ℝ)) g :=
  collision_schwartz_seminorm_le hγ

/-- **Continuity of `Γ` on `𝓢 × 𝓢`** (seminorm form; the field
`CollisionOperator.gamma_continuous`, added 2026-11-17): `Γ(f, g) = µ^{−1/2}Q(µ^{1/2}f, µ^{1/2}g)`.
From `Landau.gammaWeighted_seminorm_le` (`GammaContinuity.lean`) at `m = µ^{1/2}`, `κ = κ₂`:
Guo's form `Γ(f, g) = ∂ᵢ[(Φ^{ij} * (µ^{1/2}f))∂ⱼg] − …` (conjugating `∇` by `µ^{1/2}`:
`µ^{−1/2}∂(µ^{1/2}h) = ∂h − κ₂ v h`), i.e. `Q(F, G) = tr ∇(A[F]∇G − G b[F])` with
`F = µ^{1/2}f`, `G = µ^{1/2}g` as in `collision_schwartz_seminorm_le`, whose coefficients
`A[F]`, `b[F]` grow polynomially with bounds by Schwartz seminorms of `f`. -/
theorem collision_gamma_continuous (hγ : 0 ≤ γ) : ∀ k n : ℕ,
    ∃ (s : Finset (ℕ × ℕ)) (C : ℝ), 0 ≤ C ∧
    ∀ (f g : 𝓢(Vel 3, ℝ)) (v : Vel 3), ‖v‖ ^ k * ‖iteratedFDeriv ℝ n
      (fun w => (√(mu w))⁻¹ * collision γ (fun u => √(mu u) * f u) (fun u => √(mu u) * g u) w)
        v‖ ≤
      C * (s.sup (schwartzSeminormFamily ℝ (Vel 3) ℝ)) f *
        (s.sup (schwartzSeminormFamily ℝ (Vel 3) ℝ)) g := by
  -- `µ^{1/2} = c e^{−5|v|²/12}` is a Schwartz weight with `∇µ^{1/2} = −κ₂ v µ^{1/2}`
  obtain ⟨φ, hφ⟩ := isSchwartzFn_gauss (c := 5 / 12) (by norm_num)
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = √((2 * π * (3 / 5)) ^ (-(3 : ℝ) / 2)) := ⟨_, rfl⟩
  have hm : ⇑(c • φ) = fun w => √(mu w) := by
    rw [sqrt_mu_eq_gauss, ← hc, ← hφ]
    funext w
    simp
  have hm' : ⇑(c • φ) = fun w => c * gauss (5 / 12) w := by
    rw [← hφ]; funext w; simp
  intro k n
  obtain ⟨s, C, hC, h⟩ := gammaWeighted_seminorm_le (m := c • φ) (κ := 5 / 6) hγ
    (fun v => by
      rw [hm]
      exact (Real.sqrt_pos.2 (maxwellian_pos one_pos (by norm_num) v)).ne')
    (fun v => by
      rw [hm', fderiv_const_mul ((contDiff_gauss _).differentiable (by simp) v), fderiv_gauss]
      ext y
      simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]
      ring) k n
  exact ⟨s, C, hC, fun f g v => by simpa only [hm] using h f g v⟩

/-- Additivity in the first argument (on Schwartz functions). -/
theorem collision_add_left (hγ : 0 ≤ γ) {f₁ f₂ g : Vel 3 → ℝ} (hf₁ : IsSchwartzFn f₁)
    (hf₂ : IsSchwartzFn f₂) (hg : IsSchwartzFn g) :
    collision γ (f₁ + f₂) g = collision γ f₁ g + collision γ f₂ g := by
  obtain ⟨φ₁, rfl⟩ := hf₁
  obtain ⟨φ₂, rfl⟩ := hf₂
  obtain ⟨ψ, rfl⟩ := hg
  exact collision_add_left_schwartz hγ φ₁ φ₂ ψ

/-- Additivity in the second argument (on Schwartz functions). -/
theorem collision_add_right (hγ : 0 ≤ γ) {f g₁ g₂ : Vel 3 → ℝ} (hf : IsSchwartzFn f)
    (hg₁ : IsSchwartzFn g₁) (hg₂ : IsSchwartzFn g₂) :
    collision γ f (g₁ + g₂) = collision γ f g₁ + collision γ f g₂ := by
  obtain ⟨φ, rfl⟩ := hf
  obtain ⟨ψ₁, rfl⟩ := hg₁
  obtain ⟨ψ₂, rfl⟩ := hg₂
  exact collision_add_right_schwartz hγ φ ψ₁ ψ₂

/-- Rotation (and reflection) invariance: `Q(f∘R, g∘R) = Q(f, g)∘R`. -/
theorem collision_rotation (hγ : 0 ≤ γ) {f g : Vel 3 → ℝ} (hf : IsSchwartzFn f)
    (hg : IsSchwartzFn g) (R : Vel 3 ≃ₗᵢ[ℝ] Vel 3) (v : Vel 3) :
    collision γ (fun w => f (R w)) (fun w => g (R w)) v = collision γ f g (R v) := by
  -- holds unconditionally (`Landau.collision_comp_linearIsometryEquiv`)
  have _h : 0 ≤ γ ∧ IsSchwartzFn f ∧ IsSchwartzFn g := ⟨hγ, hf, hg⟩
  exact collision_comp_linearIsometryEquiv R f g v

/-- Conservation of mass: `∫ Q(f, g) = 0` (divergence form). -/
theorem integral_collision (hγ : 0 ≤ γ) {f g : Vel 3 → ℝ} (hf : IsSchwartzFn f)
    (hg : IsSchwartzFn g) : ∫ v, collision γ f g v = 0 := by
  obtain ⟨φ, rfl⟩ := hf
  obtain ⟨ψ, rfl⟩ := hg
  exact integral_collision_schwartz hγ φ ψ

/-- Conservation of momentum and energy for the symmetrized operator. -/
theorem integral_collision_symm_mul (hγ : 0 ≤ γ) {f g : Vel 3 → ℝ} (hf : IsSchwartzFn f)
    (hg : IsSchwartzFn g) (ψ : Vel 3 → ℝ) (hψ : IsCollisionInvariant ψ) :
    ∫ v, (collision γ f g v + collision γ g f v) * ψ v = 0 := by
  obtain ⟨φ, rfl⟩ := hf
  obtain ⟨χ, rfl⟩ := hg
  exact integral_collision_add_mul_schwartz hγ φ χ hψ

/-- If `0 ≤ γ` and `g` is a Schwartz function, then `landauDissNormSq γ g` is finite. -/
theorem landauDissNormSq_lt_top (hγ : 0 ≤ γ) {g : Vel 3 → ℝ} (hg : IsSchwartzFn g) :
    landauDissNormSq γ g < ⊤ := by
  obtain ⟨φ, rfl⟩ := hg
  obtain ⟨C, -, h⟩ := landauDissNormSq_le_H1' hγ
  refine lt_of_le_of_lt (h φ) (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_)
  refine lt_of_le_of_lt (lintegral_mono fun v => ENNReal.ofReal_le_ofReal ?_)
    (integrable_weight_mul_sq_add_sq_schwartz φ (p := γ + 2) (by linarith)).lintegral_lt_top
  exact mul_le_mul_of_nonneg_right (bracket_rpow_le_one_add_norm (by linarith) v) (by positivity)

/-- **Velocity gain** `‖⟨v⟩^{(γ+2)/2} g‖² ≲ ‖g‖²_{σ,µ}` (Guo, Corollary 1; BCGJVY (5.8)). -/
theorem landau_gain_le (hγ : 0 ≤ γ) : ∃ C : ℝ, 0 < C ∧ ∀ g, IsSchwartzFn g →
    ∫⁻ v, ENNReal.ofReal (bracket v ^ (γ + 2) * g v ^ 2) ≤ ENNReal.ofReal C *
        landauDissNormSq γ g := by
  obtain ⟨c, hc, hlow⟩ := landauDiss_integrand_ge hγ
  have hk : kappa2 ^ 2 = 25 / 36 := by norm_num [kappa2]
  set C := (4 + 2 ^ (γ + 1)) / (c * kappa2 ^ 2) with hCdef
  have hC : 0 < C := by rw [hCdef, hk]; positivity
  refine ⟨C, hC, fun g hg => ?_⟩
  obtain ⟨φ, rfl⟩ := hg
  have hgn : ∀ v, ‖gradient φ v‖ = ‖fderiv ℝ φ v‖ := fun v => by
    rw [gradient, LinearIsometryEquiv.norm_map]
  obtain ⟨j0, j0'⟩ := integrable_weight_mul_sq_and_sq_schwartz φ (p := 0) le_rfl
  obtain ⟨j2, -⟩ := integrable_weight_mul_sq_and_sq_schwartz φ (p := 2) (by norm_num)
  obtain ⟨jg, -⟩ := integrable_weight_mul_sq_and_sq_schwartz φ (p := γ + 2) (by linarith)
  simp only [rpow_zero, one_mul] at j0 j0'
  have hφc := φ.continuous
  have hDc : Continuous fun v => ‖fderiv ℝ φ v‖ :=
    (SchwartzMap.fderivCLM ℝ (Vel 3) ℝ φ).continuous.norm
  have hWc : Continuous fun v : Vel 3 => (1 + ‖v‖) ^ γ :=
    Continuous.rpow_const (by fun_prop) fun v => Or.inl (by positivity)
  have hWc2 : Continuous fun v : Vel 3 => (1 + ‖v‖) ^ (γ + 2) :=
    Continuous.rpow_const (by fun_prop) fun v => Or.inl (by positivity)
  have hJc : Continuous fun v : Vel 3 => bracket v ^ (γ + 2) :=
    Continuous.rpow_const (by unfold bracket; fun_prop) fun v => Or.inr (by linarith)
  -- `P = ∫ ⟨v⟩^γ |v|² φ²`
  have iP : Integrable fun v : Vel 3 => (1 + ‖v‖) ^ γ * ‖v‖ ^ 2 * φ v ^ 2 := by
    refine jg.mono' ((hWc.mul (by fun_prop)).mul (hφc.pow 2)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun v => ?_)
    have h1 : 0 < 1 + ‖v‖ := by positivity
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), rpow_add h1, rpow_two]
    have : ‖v‖ ^ 2 ≤ (1 + ‖v‖) ^ 2 := by gcongr; linarith
    gcongr
  have iJ : Integrable fun v : Vel 3 => bracket v ^ (γ + 2) * φ v ^ 2 :=
    jg.mono' (hJc.mul (hφc.pow 2)).aestronglyMeasurable (Filter.Eventually.of_forall fun v => by
      rw [Real.norm_eq_abs, abs_of_nonneg (by unfold bracket; positivity)]
      exact mul_le_mul_of_nonneg_right (bracket_rpow_le_one_add_norm (by linarith) v)
        (sq_nonneg _))
  have iA : Integrable fun v : Vel 3 => 4 * ((1 + ‖v‖) ^ γ * ‖v‖ ^ 2 * φ v ^ 2) +
      2 ^ (γ + 1) * φ v ^ 2 := (iP.const_mul 4).add (j0.const_mul _)
  have iL : Integrable fun v : Vel 3 =>
      c * (‖fderiv ℝ φ v‖ ^ 2 + kappa2 ^ 2 * ((1 + ‖v‖) ^ γ * ‖v‖ ^ 2 * φ v ^ 2)) :=
    (j0'.add (iP.const_mul _)).const_mul c
  -- the real inequality
  have hHardy := mul_integral_sq_le_integral_norm_sq_mul_sq_add_schwartz φ
  have iH : Integrable fun v : Vel 3 => ‖v‖ ^ 2 * φ v ^ 2 + ‖gradient φ v‖ ^ 2 := by
    refine (iP.add j0').mono' ((by fun_prop : Continuous fun v : Vel 3 => ‖v‖ ^ 2 * φ v ^ 2).add
      ((gradS φ).continuous.norm.pow 2)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun v => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), hgn]
    simp only [Pi.add_apply]
    have hW : 1 ≤ (1 + ‖v‖) ^ γ := one_le_rpow (by linarith [norm_nonneg v]) hγ
    have : ‖v‖ ^ 2 * φ v ^ 2 ≤ (1 + ‖v‖) ^ γ * ‖v‖ ^ 2 * φ v ^ 2 := by
      rw [mul_assoc]; exact le_mul_of_one_le_left (by positivity) hW
    linarith
  have hH2 : ∫ v, (‖v‖ ^ 2 * φ v ^ 2 + ‖gradient φ v‖ ^ 2) ≤
      ∫ v, ((1 + ‖v‖) ^ γ * ‖v‖ ^ 2 * φ v ^ 2 + ‖fderiv ℝ φ v‖ ^ 2) := by
    refine integral_mono iH (iP.add j0') fun v => ?_
    simp only [hgn]
    have hW : 1 ≤ (1 + ‖v‖) ^ γ := one_le_rpow (by linarith [norm_nonneg v]) hγ
    have : ‖v‖ ^ 2 * φ v ^ 2 ≤ (1 + ‖v‖) ^ γ * ‖v‖ ^ 2 * φ v ^ 2 := by
      rw [mul_assoc]; exact le_mul_of_one_le_left (by positivity) hW
    linarith
  rw [integral_add iP j0'] at hH2
  set P := ∫ v : Vel 3, (1 + ‖v‖) ^ γ * ‖v‖ ^ 2 * φ v ^ 2
  set Q := ∫ v : Vel 3, ‖fderiv ℝ φ v‖ ^ 2
  set G := ∫ v : Vel 3, φ v ^ 2
  have hP0 : 0 ≤ P := integral_nonneg fun v => by positivity
  have hQ0 : 0 ≤ Q := integral_nonneg fun v => by positivity
  have hreal : ∫ v, bracket v ^ (γ + 2) * φ v ^ 2 ≤
      C * ∫ v, c * (‖fderiv ℝ φ v‖ ^ 2 + kappa2 ^ 2 * ((1 + ‖v‖) ^ γ * ‖v‖ ^ 2 * φ v ^ 2)) := by
    have e1 : ∫ v, bracket v ^ (γ + 2) * φ v ^ 2 ≤ ∫ v, (4 * ((1 + ‖v‖) ^ γ * ‖v‖ ^ 2 * φ v ^ 2) +
        2 ^ (γ + 1) * φ v ^ 2) := by
      refine integral_mono iJ iA fun v => ?_
      have h1 := bracket_rpow_le_one_add_norm (p := γ + 2) (by linarith) v
      have h2 := weight_le_aux hγ (0 : Vel 3) v
      simp only [sub_zero] at h2
      have h3 : 0 ≤ φ v ^ 2 := sq_nonneg _
      nlinarith [mul_le_mul_of_nonneg_right h1 h3, mul_le_mul_of_nonneg_right h2 h3]
    rw [integral_add (iP.const_mul 4) (j0.const_mul _), integral_const_mul,
      integral_const_mul] at e1
    rw [integral_const_mul, integral_add j0' (iP.const_mul _), integral_const_mul]
    have h3 : (3 : ℝ) * G ≤ P + Q := by
      have := hHardy; push_cast at this; linarith
    have h2γ : 0 ≤ (2 : ℝ) ^ (γ + 1) := by positivity
    have hCe : C * (c * (Q + kappa2 ^ 2 * P)) ≥ (4 + 2 ^ (γ + 1)) * (P + Q) := by
      rw [hCdef, hk]
      have hc' : c * (25 / 36) ≠ 0 := by positivity
      rw [ge_iff_le, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      nlinarith [mul_nonneg h2γ hQ0, mul_nonneg h2γ hP0]
    nlinarith [mul_le_mul_of_nonneg_left h3 h2γ]
  calc ∫⁻ v, ENNReal.ofReal (bracket v ^ (γ + 2) * φ v ^ 2)
      = ENNReal.ofReal (∫ v, bracket v ^ (γ + 2) * φ v ^ 2) :=
        (ofReal_integral_eq_lintegral_ofReal iJ (Filter.Eventually.of_forall fun v => by
          simp only [Pi.zero_apply]; unfold bracket; positivity)).symm
    _ ≤ ENNReal.ofReal (C * ∫ v, c * (‖fderiv ℝ φ v‖ ^ 2 +
          kappa2 ^ 2 * ((1 + ‖v‖) ^ γ * ‖v‖ ^ 2 * φ v ^ 2))) := ENNReal.ofReal_le_ofReal hreal
    _ = ENNReal.ofReal C * ∫⁻ v, ENNReal.ofReal (c * (‖fderiv ℝ φ v‖ ^ 2 +
          kappa2 ^ 2 * ((1 + ‖v‖) ^ γ * ‖v‖ ^ 2 * φ v ^ 2))) := by
        rw [ENNReal.ofReal_mul hC.le, ofReal_integral_eq_lintegral_ofReal iL
          (Filter.Eventually.of_forall fun v => by simp only [Pi.zero_apply]; positivity)]
    _ ≤ ENNReal.ofReal C * landauDissNormSq γ φ := by
        gcongr
        unfold landauDissNormSq
        refine lintegral_mono fun v => ENNReal.ofReal_le_ofReal ?_
        have h := hlow v (gradient φ v) (φ v)
        rwa [hgn] at h

/-- `‖g‖²_{σ,µ} ≲ ∫ ⟨v⟩^{γ+2}(g² + |∇g|²)` (from `A[µ] ≲ ⟨v⟩^{γ+2}`, (5.1c), (5.2b)). -/
theorem landauDissNormSq_le_H1 (hγ : 0 ≤ γ) : ∃ C : ℝ, 0 < C ∧ ∀ g, IsSchwartzFn g →
    landauDissNormSq γ g ≤ ENNReal.ofReal C *
      ∫⁻ v, ENNReal.ofReal (bracket v ^ (γ + 2) * (g v ^ 2 + ‖fderiv ℝ g v‖ ^ 2)) := by
  obtain ⟨C, hC, h⟩ := landauDissNormSq_le_H1' hγ
  exact ⟨C, hC, fun g _ => h g⟩

/-! ### The two hypotheses (generic Landau theory, to be supplied by part A) -/

/-- **Guo's coercivity at `µ`** (BCGJVY Lemma 6.4 at the reference Gaussian; Guo 2002, Lemma 5):
`⟨L_µ g, g⟩ ≤ −C̄_γ ‖P_m g‖²_{σ,µ}`. -/
def LandauCoercive (γ : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ g, IsSchwartzFn g →
    ∫ v, (√(mu v))⁻¹ * (collision γ mu (fun w => √(mu w) * g w) v +
      collision γ (fun w => √(mu w) * g w) mu v) * g v ≤
        -C * (landauDissNormSq γ (refProjMicro g)).toReal

/-- **Guo's trilinear estimate at `µ`** (Guo 2002, Theorem 3; BCGJVY Lemma 5.4 at `C̄_s = 1`):
`|⟨Γ(f, g), h⟩| ≲ (‖f‖₂‖g‖_σ + ‖f‖_σ‖g‖₂)‖h‖_σ`. -/
def LandauTrilinear (γ : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ f g h, IsSchwartzFn f → IsSchwartzFn g → IsSchwartzFn h →
    |∫ v, (√(mu v))⁻¹ * collision γ (fun w => √(mu w) * f w) (fun w => √(mu w) * g w) v * h v| ≤
      C * (l2Norm f * √(landauDissNormSq γ g).toReal +
        √(landauDissNormSq γ f).toReal * l2Norm g) * √(landauDissNormSq γ h).toReal

/-! ### Bridges to the generic files `Landau.{Coercivity,Trilinear}`

`GuoCoercive` and `exists_abs_integral_nonlinOp_mul_le` are stated for `C²_c` functions; the two
hypotheses here are stated for Schwartz functions. The extension by density is
`GuoCoercive.coercive_schwartz` (cutoff approximation, `Landau/CoercivityDensity.lean`, with the
bilinear bound from Lemma 5.4); `exists_trilinear_schwartz` is Lemma 5.4 itself. All proved. -/

/-- A Schwartz function times a function of temperate growth is Schwartz. -/
theorem IsSchwartzFn.temperate_mul {f p : Vel 3 → ℝ} (hf : IsSchwartzFn f)
    (hp : p.HasTemperateGrowth) : IsSchwartzFn fun w => p w * f w := by
  obtain ⟨φ, rfl⟩ := hf
  exact ⟨SchwartzMap.smulLeftCLM ℝ p φ, by
    funext w; rw [SchwartzMap.smulLeftCLM_apply_apply hp, smul_eq_mul]⟩

/-- If `g` is a Schwartz function, then `refProjMicro g` is a Schwartz function. -/
theorem isSchwartzFn_refProjMicro {g : Vel 3 → ℝ} (hg : IsSchwartzFn g) :
    IsSchwartzFn (refProjMicro g) := by
  obtain ⟨φ, rfl⟩ := hg
  choose ψ hψ using Implosion.isSchwartzFn_refBasis_lb
  refine ⟨φ - ∑ i, (∫ w, φ w * refBasis i w) • ψ i, ?_⟩
  funext v
  simp [refProjMicro, refProjMacro, hψ]

/-- `sqrtMaxwellian (0 : Vel 3) (3 / 5)` is given pointwise by `fun v => √(mu v)`. -/
theorem sqrtMaxwellian_eq_sqrt_mu : sqrtMaxwellian (0 : Vel 3) (3 / 5) = fun v => √(mu v) := rfl

/-- `refBasis 0 v` equals `macroBasis 0 (3 / 5) .mass v` and `(∀ j : Fin 3, refBasis
j.succ.castSucc v = macroBasis 0 (3 / 5) (.mom j) v)` and `refBasis 4 v` equals `macroBasis 0 (3 /
5) .energy v`. -/
theorem refBasis_eq_macroBasis (v : Vel 3) :
    refBasis 0 v = macroBasis 0 (3 / 5) .mass v ∧
    (∀ j : Fin 3, refBasis j.succ.castSucc v = macroBasis 0 (3 / 5) (.mom j) v) ∧
    refBasis 4 v = macroBasis 0 (3 / 5) .energy v := by
  have hk : √kappa = (√(3 / 5 : ℝ))⁻¹ := by
    rw [← Real.sqrt_inv, kappa]; norm_num
  refine ⟨by simp [refBasis, macroBasis, refPoly, hydroPoly, mu], fun j => ?_, ?_⟩
  · fin_cases j <;>
      simp [refBasis, macroBasis, refPoly, hydroPoly, mu, hk, div_eq_inv_mul]
  · simp only [refBasis, macroBasis, refPoly, hydroPoly, mu, sub_zero, kappa]
    congr 1
    norm_num
    ring

/-- `refProjMacro g` equals `macroProj 0 (3 / 5) g`. -/
theorem refProjMacro_eq_macroProj (g : Vel 3 → ℝ) : refProjMacro g = macroProj 0 (3 / 5) g := by
  funext v
  unfold refProjMacro macroProj
  rw [Fin.sum_univ_five, HydroIdx.sum_eq, Fin.sum_univ_three]
  have e : ∀ (i : Fin 5) (k : HydroIdx 3), (∀ w, refBasis i w = macroBasis 0 (3 / 5) k w) →
      (∫ w, g w * refBasis i w) * refBasis i v =
        (∫ w, g w * macroBasis 0 (3 / 5) k w) * macroBasis 0 (3 / 5) k v := fun i k hik => by
    simp only [hik]
  rw [e 0 .mass fun w => (refBasis_eq_macroBasis w).1,
    e 1 (.mom 0) fun w => (refBasis_eq_macroBasis w).2.1 0,
    e 2 (.mom 1) fun w => (refBasis_eq_macroBasis w).2.1 1,
    e 3 (.mom 2) fun w => (refBasis_eq_macroBasis w).2.1 2,
    e 4 .energy fun w => (refBasis_eq_macroBasis w).2.2]
  ring

/-- `refProjMicro g` is given pointwise by `fun v => g v - macroProj 0 (3 / 5) g v`. -/
theorem refProjMicro_eq (g : Vel 3 → ℝ) :
    refProjMicro g = fun v => g v - macroProj 0 (3 / 5) g v := by
  funext v; rw [refProjMicro, refProjMacro_eq_macroProj]

/-- The integrand of the σ-norm at `µ` is integrable for Schwartz `h`. -/
theorem integrable_sigma_integrand (hγ : 0 ≤ γ) {h : Vel 3 → ℝ} (hh : IsSchwartzFn h) :
    Integrable fun v : Vel 3 =>
      ⟪diffMatrix γ (maxwellian 1 0 (3 / 5)) v (gradient h v), gradient h v⟫ +
        ⟪diffMatrix γ (maxwellian 1 0 (3 / 5)) v ((2 * (3 / 5 : ℝ))⁻¹ • (v - 0)),
          (2 * (3 / 5 : ℝ))⁻¹ • (v - 0)⟫ * h v ^ 2 := by
  obtain ⟨φ, rfl⟩ := hh
  obtain ⟨μS, hμS⟩ := isSchwartzFn_mu
  have hκ : ((2 : ℝ) * (3 / 5))⁻¹ = kappa2 := by norm_num [kappa2]
  have hint : ∀ v : Vel 3,
      ⟪diffMatrix γ (maxwellian 1 0 (3 / 5)) v (gradient φ v), gradient φ v⟫ +
        ⟪diffMatrix γ (maxwellian 1 0 (3 / 5)) v ((2 * (3 / 5 : ℝ))⁻¹ • (v - 0)),
          (2 * (3 / 5 : ℝ))⁻¹ • (v - 0)⟫ * φ v ^ 2 =
      ⟪diffMatrix γ mu v (gradient φ v), gradient φ v⟫ +
        kappa2 ^ 2 * ⟪diffMatrix γ mu v v, v⟫ * φ v ^ 2 := fun v => by
    rw [hκ, sub_zero, diffMatrix_smul_right, real_inner_smul_left, real_inner_smul_right]
    unfold mu; ring
  have hnn : ∀ v : Vel 3, 0 ≤ ⟪diffMatrix γ mu v (gradient φ v), gradient φ v⟫ +
      kappa2 ^ 2 * ⟪diffMatrix γ mu v v, v⟫ * φ v ^ 2 := fun v => by
    have hm : ∀ w, 0 ≤ mu w := fun w => maxwellian_nonneg zero_le_one (by norm_num) w
    have h1 := inner_diffMatrix_self_nonneg γ hm v (gradient φ v)
    have h2 := inner_diffMatrix_self_nonneg γ hm v v
    positivity
  obtain ⟨C, hC, hle⟩ := landauDiss_integrand_le hγ
  have hcont : Continuous fun v : Vel 3 => ⟪diffMatrix γ mu v (gradient φ v), gradient φ v⟫ +
      kappa2 ^ 2 * ⟪diffMatrix γ mu v v, v⟫ * φ v ^ 2 := by
    have hA := (hasTemperateGrowth_diffCLM (γ := γ) (by linarith) μS).1.continuous
    have e : ∀ v ξ, diffMatrix γ mu v ξ = diffCLM γ μS v ξ := fun v ξ => by
      rw [← hμS]; exact diffMatrix_eq_diffCLM (by linarith) μS v ξ
    simp only [e]
    have hg : Continuous (gradient (⇑φ)) := (gradS φ).continuous
    exact ((hA.clm_apply hg).inner hg).add
      ((continuous_const.mul ((hA.clm_apply continuous_id).inner continuous_id)).mul
        (φ.continuous.pow 2))
  have hI : Integrable fun v : Vel 3 => ⟪diffMatrix γ mu v (gradient φ v), gradient φ v⟫ +
      kappa2 ^ 2 * ⟪diffMatrix γ mu v v, v⟫ * φ v ^ 2 := by
    refine ((integrable_weight_mul_sq_add_sq_schwartz φ (p := γ + 2) (by linarith)).const_mul
      C).mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun v => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hnn v)]
    have hgn : ‖gradient φ v‖ = ‖fderiv ℝ φ v‖ := by
      rw [gradient, LinearIsometryEquiv.norm_map]
    have := hle v (gradient φ v) (φ v)
    rw [hgn] at this
    refine this.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (bracket_rpow_le_one_add_norm (by linarith) v) (by positivity)) hC.le)
  exact hI.congr (Filter.Eventually.of_forall fun v => (hint v).symm)


/-- `‖h‖²_{σ,µ}` is the generic σ-norm `sigmaNormSq γ 1 0 (3/5)` (`κ₂ = (2θ)⁻¹`), for Schwartz
`h`. -/
theorem landauDissNormSq_eq_sigmaNormSq (hγ : 0 ≤ γ) {h : Vel 3 → ℝ} (hh : IsSchwartzFn h) :
    landauDissNormSq γ h = ENNReal.ofReal (sigmaNormSq γ 1 0 (3 / 5) h) := by
  obtain ⟨φ, rfl⟩ := hh
  obtain ⟨μS, hμS⟩ := isSchwartzFn_mu
  have hκ : ((2 : ℝ) * (3 / 5))⁻¹ = kappa2 := by norm_num [kappa2]
  have hint : ∀ v : Vel 3,
      ⟪diffMatrix γ (maxwellian 1 0 (3 / 5)) v (gradient φ v), gradient φ v⟫ +
        ⟪diffMatrix γ (maxwellian 1 0 (3 / 5)) v ((2 * (3 / 5 : ℝ))⁻¹ • (v - 0)),
          (2 * (3 / 5 : ℝ))⁻¹ • (v - 0)⟫ * φ v ^ 2 =
      ⟪diffMatrix γ mu v (gradient φ v), gradient φ v⟫ +
        kappa2 ^ 2 * ⟪diffMatrix γ mu v v, v⟫ * φ v ^ 2 := fun v => by
    rw [hκ, sub_zero, diffMatrix_smul_right, real_inner_smul_left, real_inner_smul_right]
    unfold mu; ring
  have hnn : ∀ v : Vel 3, 0 ≤ ⟪diffMatrix γ mu v (gradient φ v), gradient φ v⟫ +
      kappa2 ^ 2 * ⟪diffMatrix γ mu v v, v⟫ * φ v ^ 2 := fun v => by
    have hm : ∀ w, 0 ≤ mu w := fun w => maxwellian_nonneg zero_le_one (by norm_num) w
    have h1 := inner_diffMatrix_self_nonneg γ hm v (gradient φ v)
    have h2 := inner_diffMatrix_self_nonneg γ hm v v
    positivity
  obtain ⟨C, hC, hle⟩ := landauDiss_integrand_le hγ
  have hcont : Continuous fun v : Vel 3 => ⟪diffMatrix γ mu v (gradient φ v), gradient φ v⟫ +
      kappa2 ^ 2 * ⟪diffMatrix γ mu v v, v⟫ * φ v ^ 2 := by
    have hA := (hasTemperateGrowth_diffCLM (γ := γ) (by linarith) μS).1.continuous
    have e : ∀ v ξ, diffMatrix γ mu v ξ = diffCLM γ μS v ξ := fun v ξ => by
      rw [← hμS]; exact diffMatrix_eq_diffCLM (by linarith) μS v ξ
    simp only [e]
    have hg : Continuous (gradient (⇑φ)) := (gradS φ).continuous
    exact ((hA.clm_apply hg).inner hg).add
      ((continuous_const.mul ((hA.clm_apply continuous_id).inner continuous_id)).mul
        (φ.continuous.pow 2))
  have hI : Integrable fun v : Vel 3 => ⟪diffMatrix γ mu v (gradient φ v), gradient φ v⟫ +
      kappa2 ^ 2 * ⟪diffMatrix γ mu v v, v⟫ * φ v ^ 2 := by
    refine ((integrable_weight_mul_sq_add_sq_schwartz φ (p := γ + 2) (by linarith)).const_mul
      C).mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun v => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hnn v)]
    have hgn : ‖gradient φ v‖ = ‖fderiv ℝ φ v‖ := by
      rw [gradient, LinearIsometryEquiv.norm_map]
    have := hle v (gradient φ v) (φ v)
    rw [hgn] at this
    refine this.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (bracket_rpow_le_one_add_norm (by linarith) v) (by positivity)) hC.le)
  unfold landauDissNormSq sigmaNormSq
  simp only [hint]
  exact (ofReal_integral_eq_lintegral_ofReal hI (Filter.Eventually.of_forall hnn)).symm

/-- `sigmaNormSq γ 1 0 (3 / 5) h` is nonnegative. -/
theorem sigmaNormSq_nonneg (γ : ℝ) (h : Vel 3 → ℝ) : 0 ≤ sigmaNormSq γ 1 0 (3 / 5) h := by
  have hm : ∀ w : Vel 3, 0 ≤ maxwellian 1 0 (3 / 5) w :=
    fun w => maxwellian_nonneg zero_le_one (by norm_num) w
  refine integral_nonneg fun v => ?_
  have h1 := inner_diffMatrix_self_nonneg γ hm v (gradient h v)
  have h2 := inner_diffMatrix_self_nonneg γ hm v ((2 * (3 / 5 : ℝ))⁻¹ • (v - 0))
  positivity

/-- **The triangle inequality for `‖·‖_{σ,µ}` on Schwartz functions** (the field
`CollisionOperator.dissNorm_add_le`). The former statement `landauDissNorm_add_le` for arbitrary
`f g` was false and has been deleted: `gradient` is `0` where a function is not differentiable.
Counterexample: `h = µ`, `f = ½ 1_{v₁ ∉ ℚ} h`, `g = h − f`. Then `f`, `g` are discontinuous
wherever `h ≠ 0`, so `∇f = ∇g = 0` a.e., while `f + g = h` is smooth; hence
`‖f‖_σ + ‖g‖_σ = (½ + ½) κ₂ ‖⟪A[µ]v, v⟫^{1/2} h‖_{L²} < ‖h‖_σ` (the gradient term
`∫ ⟪A[µ]∇h, ∇h⟫ > 0` is lost). -/
theorem landauDissNorm_add_le_schwartz (hγ : 0 ≤ γ) {f g : Vel 3 → ℝ} (hf : IsSchwartzFn f)
    (hg : IsSchwartzFn g) :
    landauDissNormSq γ (f + g) ^ (1 / 2 : ℝ) ≤
      landauDissNormSq γ f ^ (1 / 2 : ℝ) + landauDissNormSq γ g ^ (1 / 2 : ℝ) := by
  set M : Vel 3 → ℝ := maxwellian 1 0 (3 / 5) with hM
  set ℓ : Vel 3 → Vel 3 := fun v => (2 * (3 / 5 : ℝ))⁻¹ • (v - 0) with hℓ
  set I : (Vel 3 → ℝ) → Vel 3 → ℝ := fun h v =>
    ⟪diffMatrix γ M v (gradient h v), gradient h v⟫ + ⟪diffMatrix γ M v (ℓ v), ℓ v⟫ * h v ^ 2
    with hI
  set J : Vel 3 → ℝ := fun v =>
    ⟪diffMatrix γ M v (gradient f v), gradient g v⟫ + ⟪diffMatrix γ M v (ℓ v), ℓ v⟫ * (f v * g v)
    with hJ
  have hMm : AEStronglyMeasurable M := continuous_maxwellian.aestronglyMeasurable
  have hMi : Integrable fun w : Vel 3 => (1 + ‖w‖) ^ (γ + 2) * M w := by
    have := integrable_weight_center_mul_maxwellian (ρ := 1) (θ := (3 / 5 : ℝ)) (by norm_num)
      (k := γ + 2) (by linarith) (0 : Vel 3)
    simpa only [sub_zero] using this
  have hMi' : Integrable fun w : Vel 3 => (1 + ‖w - 0‖) ^ (γ + 2) * M w := by
    simpa only [sub_zero] using hMi
  have hfd := hf.choose.differentiable
  have hgd := hg.choose.differentiable
  rw [hf.choose_spec] at hfd
  rw [hg.choose_spec] at hgd
  -- the pointwise quadratic expansion
  have hexp : ∀ (t : ℝ) (v : Vel 3), I (fun x => f x + t * g x) v = I f v + 2 * t * J v +
      t ^ 2 * I g v := by
    intro t v
    have hgr : gradient (fun x => f x + t * g x) v = gradient f v + t • gradient g v := by
      rw [gradient_add_eq (hfd v) ((hgd v).const_mul t), gradient_const_mul]
    have hc := inner_diffMatrix_comm (by linarith) hMm hMi' v (gradient g v) (gradient f v)
    simp only [hI, hJ, hgr, diffMatrix_add_right (by linarith) hMm hMi, diffMatrix_smul_right,
      inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
    rw [hc, real_inner_comm (gradient g v)]
    ring
  have hsch : ∀ t : ℝ, IsSchwartzFn fun x => f x + t * g x := fun t => by
    obtain ⟨φ, hφ⟩ := hf; obtain ⟨ψ, hψ⟩ := hg
    exact ⟨φ + t • ψ, by funext x; simp [← hφ, ← hψ]⟩
  have hIi : ∀ {h : Vel 3 → ℝ}, IsSchwartzFn h → Integrable (I h) := fun hh =>
    integrable_sigma_integrand hγ hh
  have hQ : ∀ {h : Vel 3 → ℝ}, IsSchwartzFn h → sigmaNormSq γ 1 0 (3 / 5) h = ∫ v, I h v :=
    fun _ => rfl
  have hJi : Integrable J := by
    have h1 := hIi (hsch 1)
    have h2 := hIi (hsch (-1))
    refine ((h1.sub h2).div_const 4).congr (Filter.Eventually.of_forall fun v => ?_)
    simp only [Pi.sub_apply, hexp]
    ring
  have hQexp : ∀ t : ℝ, sigmaNormSq γ 1 0 (3 / 5) (fun x => f x + t * g x) =
      sigmaNormSq γ 1 0 (3 / 5) f + 2 * t * (∫ v, J v) + t ^ 2 * sigmaNormSq γ 1 0 (3 / 5) g := by
    intro t
    rw [hQ (hsch t), hQ hf, hQ hg]
    simp only [hexp]
    have i1 : Integrable fun v => I f v + 2 * t * J v := (hIi hf).add (hJi.const_mul _)
    have i2 : Integrable fun v => t ^ 2 * I g v := (hIi hg).const_mul _
    rw [integral_add i1 i2, integral_add (hIi hf) (hJi.const_mul _), integral_const_mul,
      integral_const_mul]
  set a := sigmaNormSq γ 1 0 (3 / 5) f
  set b := sigmaNormSq γ 1 0 (3 / 5) g
  set j := ∫ v, J v
  have ha : 0 ≤ a := sigmaNormSq_nonneg γ f
  have hb : 0 ≤ b := sigmaNormSq_nonneg γ g
  have hdisc : discrim b (2 * j) a ≤ 0 := discrim_le_zero fun t => by
    have := sigmaNormSq_nonneg γ (fun x => f x + t * g x)
    rw [hQexp] at this; nlinarith
  rw [discrim] at hdisc
  have hj : j ≤ √a * √b := by
    have h1 : j ^ 2 ≤ a * b := by nlinarith
    have h2 : |j| ≤ √(a * b) := Real.abs_le_sqrt h1
    rw [Real.sqrt_mul ha] at h2
    exact (le_abs_self j).trans h2
  have h1 : (fun x => f x + 1 * g x) = f + g := by funext x; simp
  have hsum : sigmaNormSq γ 1 0 (3 / 5) (f + g) ≤ (√a + √b) ^ 2 := by
    rw [← h1, hQexp]
    nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb]
  have hfg : IsSchwartzFn (f + g) := by rw [← h1]; exact hsch 1
  rw [landauDissNormSq_eq_sigmaNormSq hγ hfg, landauDissNormSq_eq_sigmaNormSq hγ hf,
    landauDissNormSq_eq_sigmaNormSq hγ hg,
    ENNReal.ofReal_rpow_of_nonneg (sigmaNormSq_nonneg γ _) (by norm_num),
    ENNReal.ofReal_rpow_of_nonneg ha (by norm_num), ENNReal.ofReal_rpow_of_nonneg hb (by norm_num),
    ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow,
    ← ENNReal.ofReal_add (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  calc √(sigmaNormSq γ 1 0 (3 / 5) (f + g)) ≤ √((√a + √b) ^ 2) := Real.sqrt_le_sqrt hsum
    _ = √a + √b := Real.sqrt_sq (by positivity)

/-- If `f` is a Schwartz function, then `l2Norm f` equals `√(∫ v, f v ^ 2)`. -/
theorem l2Norm_eq_sqrt_integral {f : Vel 3 → ℝ} (hf : IsSchwartzFn f) :
    l2Norm f = √(∫ v, f v ^ 2) := by
  obtain ⟨φ, rfl⟩ := hf
  obtain ⟨j, -⟩ := integrable_weight_mul_sq_and_sq_schwartz φ (p := 0) le_rfl
  simp only [rpow_zero, one_mul] at j
  rw [l2Norm, l2NormSq, ← ofReal_integral_eq_lintegral_ofReal j
    (Filter.Eventually.of_forall fun v => sq_nonneg _),
    ENNReal.toReal_ofReal (integral_nonneg fun v => sq_nonneg _)]

/-- **The trilinear estimate at `µ` on Schwartz functions** (Guo, Thm. 3; BCGJVY Lemma 5.4 at
`c = 1`, `u = 0`): `|⟨N(f, g), h⟩| ≲ ‖f‖_{L²} ‖g‖_{σ,µ} ‖h‖_{σ,µ}`. From `Nloc_le` (with `N = 0`)
and the decomposition `N = Σᵢ Nᵢ` (`nonlinLoc_eq_sum`), as in `abs_integral_nonlinColl_le`;
`sigmaLoc γ 1 0 = ‖·‖_{σ,µ}` (`landauDissNormSq_toReal`), `wL2 0 1 0 = ‖·‖_{L²}`. -/
theorem exists_trilinear_schwartz (hγ : 0 ≤ γ) : ∃ C : ℝ, ∀ f g h : Vel 3 → ℝ,
    IsSchwartzFn f → IsSchwartzFn g → IsSchwartzFn h →
      |∫ v, nonlinOp γ 0 (3 / 5) f g v * h v| ≤
        C * √(∫ v, f v ^ 2) * √(sigmaNormSq γ 1 0 (3 / 5) g) *
          √(sigmaNormSq γ 1 0 (3 / 5) h) := by
  obtain ⟨C, hC⟩ := Nloc_le hγ 0 le_rfl
  have hσ : ∀ {φ : Vel 3 → ℝ}, IsSchwartzFn φ →
      sigmaLoc γ 1 0 φ = √(sigmaNormSq γ 1 0 (3 / 5) φ) := by
    intro φ hφ
    rw [sigmaLoc, ← landauDissNormSq_toReal hγ hφ]
    congr 2
    simp [sigmaLocSq]
  refine ⟨6 * |C|, fun f g h hf hg hh => ?_⟩
  have e : ∀ v, nonlinOp γ 0 (3 / 5) f g v * h v = ∑ i, Nloc γ 1 0 i f g v * h v := fun v => by
    rw [← Finset.sum_mul, ← nonlinLoc_eq_sum hγ one_pos 0 hf hg v]
    simp [nonlinLoc, nonlinOp, M1loc, sqrtMaxwellian]
  simp_rw [e]
  rw [integral_finsetSum _ fun i _ => integrable_Nloc_mul hγ one_pos 0 hf hg hh i]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hl : wL2 0 1 0 f = √(∫ v, f v ^ 2) := by rw [wL2_zero, l2Norm_eq_sqrt_integral hf]
  set P := √(∫ v, f v ^ 2) * √(sigmaNormSq γ 1 0 (3 / 5) g) *
    √(sigmaNormSq γ 1 0 (3 / 5) h) with hP
  have hX : 0 ≤ P := by positivity
  calc ∑ i, |∫ v, Nloc γ 1 0 i f g v * h v| ≤ ∑ _i : Fin 6, |C| * P := by
        refine Finset.sum_le_sum fun i _ => (hC i 1 one_pos 0 _ _ _ hf hg hh).trans ?_
        rw [hl, hσ hg, hσ hh, inv_one, one_pow, mul_one]
        calc C * √(∫ v, f v ^ 2) * √(sigmaNormSq γ 1 0 (3 / 5) g) *
              √(sigmaNormSq γ 1 0 (3 / 5) h) = C * P := by rw [hP]; ring
          _ ≤ _ := mul_le_mul_of_nonneg_right (le_abs_self C) hX
    _ = _ := by rw [hP]; simp; ring

/-! ### Helpers for the density step (`GuoCoercive.coercive_schwartz`) -/

/-- `√σ` is subadditive on Schwartz functions (real form of `landauDissNorm_add_le_schwartz`). -/
theorem sqrt_sigmaNormSq_add_le (hγ : 0 ≤ γ) {f g : Vel 3 → ℝ} (hf : IsSchwartzFn f)
    (hg : IsSchwartzFn g) :
    √(sigmaNormSq γ 1 0 (3 / 5) (f + g)) ≤
      √(sigmaNormSq γ 1 0 (3 / 5) f) + √(sigmaNormSq γ 1 0 (3 / 5) g) := by
  have hfg : IsSchwartzFn (f + g) := by
    obtain ⟨φ, rfl⟩ := hf; obtain ⟨ψ, rfl⟩ := hg; exact ⟨φ + ψ, rfl⟩
  have h := landauDissNorm_add_le_schwartz hγ hf hg
  have e : ∀ {h : Vel 3 → ℝ}, IsSchwartzFn h →
      landauDissNormSq γ h ^ (1 / 2 : ℝ) = ENNReal.ofReal √(sigmaNormSq γ 1 0 (3 / 5) h) := by
    intro h hh
    rw [landauDissNormSq_eq_sigmaNormSq hγ hh,
      ENNReal.ofReal_rpow_of_nonneg (sigmaNormSq_nonneg γ _) (by norm_num), Real.sqrt_eq_rpow]
  rw [e hfg, e hf, e hg, ← ENNReal.ofReal_add (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)] at h
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h

/-- `σ(c g) = c² σ(g)`. -/
theorem sigmaNormSq_const_mul (γ c : ℝ) (g : Vel 3 → ℝ) :
    sigmaNormSq γ 1 0 (3 / 5) (fun v => c * g v) = c ^ 2 * sigmaNormSq γ 1 0 (3 / 5) g := by
  unfold sigmaNormSq
  rw [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
  simp only [gradient_const_mul, diffMatrix_smul_right, real_inner_smul_left,
    real_inner_smul_right]
  ring

/-- `√(sigmaNormSq γ 1 0 (3 / 5) (fun v => c * g v))` equals `|c| * √(sigmaNormSq γ 1 0 (3 / 5)
g)`. -/
theorem sqrt_sigmaNormSq_const_mul (γ c : ℝ) (g : Vel 3 → ℝ) :
    √(sigmaNormSq γ 1 0 (3 / 5) (fun v => c * g v)) = |c| * √(sigmaNormSq γ 1 0 (3 / 5) g) := by
  rw [sigmaNormSq_const_mul, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

/-- `√σ` of a finite sum of Schwartz functions. -/
theorem sqrt_sigmaNormSq_sum_le (hγ : 0 ≤ γ) {ι : Type*} (S : Finset ι) {F : ι → Vel 3 → ℝ}
    (hF : ∀ i, IsSchwartzFn (F i)) :
    √(sigmaNormSq γ 1 0 (3 / 5) (fun v => ∑ i ∈ S, F i v)) ≤
      ∑ i ∈ S, √(sigmaNormSq γ 1 0 (3 / 5) (F i)) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    have := sqrt_sigmaNormSq_const_mul γ 0 (fun _ : Vel 3 => (0 : ℝ))
    simp only [zero_mul, abs_zero] at this
    rw [this]
  | insert a S ha ih =>
    have hS : IsSchwartzFn fun v => ∑ i ∈ S, F i v := by
      choose φ hφ using hF
      exact ⟨∑ i ∈ S, φ i, by funext v; simp [hφ]⟩
    simp only [Finset.sum_insert ha]
    have e : (fun v => F a v + ∑ i ∈ S, F i v) = F a + fun v => ∑ i ∈ S, F i v := rfl
    rw [e]
    exact (sqrt_sigmaNormSq_add_le hγ (hF a) hS).trans (by gcongr)

/-- `macroBasis 0 (3 / 5) i` is a Schwartz function. -/
theorem isSchwartzFn_macroBasis (i : HydroIdx 3) : IsSchwartzFn (macroBasis 0 (3 / 5) i) := by
  cases i with
  | mass =>
    convert Implosion.isSchwartzFn_refBasis_lb 0 using 1
    funext v; exact (refBasis_eq_macroBasis v).1.symm
  | mom j =>
    convert Implosion.isSchwartzFn_refBasis_lb j.succ.castSucc using 1
    funext v; exact ((refBasis_eq_macroBasis v).2.1 j).symm
  | energy =>
    convert Implosion.isSchwartzFn_refBasis_lb 4 using 1
    funext v; exact (refBasis_eq_macroBasis v).2.2.symm

/-- If `f` is a Schwartz function and `g` is a Schwartz function, then the map `fun v => f v * g
v` is a Schwartz function. -/
theorem isSchwartzFn_mul {f g : Vel 3 → ℝ} (hf : IsSchwartzFn f) (hg : IsSchwartzFn g) :
    IsSchwartzFn fun v => f v * g v := by
  obtain ⟨φ, rfl⟩ := hf
  exact IsSchwartzFn.temperate_mul hg φ.hasTemperateGrowth

/-- `√σ((I − P)h) ≤ √σ(h) + Σᵢ |⟨h, eᵢ⟩| √σ(eᵢ)`. -/
theorem sqrt_sigmaNormSq_micro_le (hγ : 0 ≤ γ) {h : Vel 3 → ℝ} (hh : IsSchwartzFn h) :
    √(sigmaNormSq γ 1 0 (3 / 5) (fun v => h v - macroProj 0 (3 / 5) h v)) ≤
      √(sigmaNormSq γ 1 0 (3 / 5) h) + ∑ i, |∫ w, h w * macroBasis 0 (3 / 5) i w| *
        √(sigmaNormSq γ 1 0 (3 / 5) (macroBasis 0 (3 / 5) i)) := by
  set c : HydroIdx 3 → ℝ := fun i => -∫ w, h w * macroBasis 0 (3 / 5) i w with hc
  have e : (fun v => h v - macroProj 0 (3 / 5) h v) =
      h + fun v => ∑ i, c i * macroBasis 0 (3 / 5) i v := by
    funext v
    simp only [Pi.add_apply, macroProj, hc, neg_mul, Finset.sum_neg_distrib]
    ring
  have hS : ∀ i, IsSchwartzFn fun v => c i * macroBasis 0 (3 / 5) i v := fun i =>
    isSchwartzFn_const_mul (isSchwartzFn_macroBasis i) _
  have hsum : IsSchwartzFn fun v => ∑ i, c i * macroBasis 0 (3 / 5) i v := by
    choose φ hφ using hS
    exact ⟨∑ i, φ i, by funext v; simp [hφ]⟩
  rw [e]
  refine (sqrt_sigmaNormSq_add_le hγ hh hsum).trans (add_le_add le_rfl ?_)
  refine (sqrt_sigmaNormSq_sum_le hγ Finset.univ hS).trans (le_of_eq ?_)
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [sqrt_sigmaNormSq_const_mul, hc, abs_neg]

/-- `N(f, g) h = Σᵢ Nᵢ(f, g) h` at `c = 1`, `u = 0` ((5.10)). -/
theorem nonlinOp_mul_eq_sum (hγ : 0 ≤ γ) {f g : Vel 3 → ℝ} (hf : IsSchwartzFn f)
    (hg : IsSchwartzFn g) (h : Vel 3 → ℝ) (v : Vel 3) :
    nonlinOp γ 0 (3 / 5) f g v * h v = ∑ i, Nloc γ 1 0 i f g v * h v := by
  rw [← Finset.sum_mul, ← nonlinLoc_eq_sum hγ one_pos 0 hf hg v]
  simp [nonlinLoc, nonlinOp, M1loc, sqrtMaxwellian]

/-- Assume `0 ≤ γ`, `f` is a Schwartz function, `g` is a Schwartz function, and `h` is a Schwartz
function. Then `fun v => nonlinOp γ 0 (3 / 5) f g v * h v` is integrable. -/
theorem integrable_nonlinOp_mul (hγ : 0 ≤ γ) {f g h : Vel 3 → ℝ} (hf : IsSchwartzFn f)
    (hg : IsSchwartzFn g) (hh : IsSchwartzFn h) :
    Integrable fun v => nonlinOp γ 0 (3 / 5) f g v * h v := by
  refine (integrable_finsetSum Finset.univ fun i _ =>
    integrable_Nloc_mul hγ one_pos 0 hf hg hh i).congr (Filter.Eventually.of_forall fun v => ?_)
  exact (nonlinOp_mul_eq_sum hγ hf hg h v).symm

/-- `sqrtMaxwellian (0 : Vel 3) (3 / 5)` is a Schwartz function. -/
theorem isSchwartzFn_sqrtMaxwellian : IsSchwartzFn (sqrtMaxwellian (0 : Vel 3) (3 / 5)) := by
  rw [sqrtMaxwellian_eq_sqrt_mu]; exact Implosion.CollWt.isSchwartzFn_sqrtMu

/-- `L_µ g = N(µ^{1/2}, g) + N(g, µ^{1/2})`. -/
theorem linOp_eq_nonlinOp (γ : ℝ) (g : Vel 3 → ℝ) (v : Vel 3) :
    linOp γ 1 0 (3 / 5) g v = nonlinOp γ 0 (3 / 5) (sqrtMaxwellian 0 (3 / 5)) g v +
      nonlinOp γ 0 (3 / 5) g (sqrtMaxwellian 0 (3 / 5)) v := by
  have e : (fun w => sqrtMaxwellian (0 : Vel 3) (3 / 5) w * sqrtMaxwellian 0 (3 / 5) w) =
      maxwellian 1 0 (3 / 5) := funext fun w => sqrtMaxwellian_mul_self (by norm_num) w
  simp only [linOp, nonlinOp, e]
  ring

/-- Assume `0 ≤ γ`, `g` is a Schwartz function, and `h` is a Schwartz function. Then `fun v =>
linOp γ 1 0 (3 / 5) g v * h v` is integrable. -/
theorem integrable_linOp_mul (hγ : 0 ≤ γ) {g h : Vel 3 → ℝ} (hg : IsSchwartzFn g)
    (hh : IsSchwartzFn h) : Integrable fun v => linOp γ 1 0 (3 / 5) g v * h v := by
  refine ((integrable_nonlinOp_mul hγ isSchwartzFn_sqrtMaxwellian hg hh).add
    (integrable_nonlinOp_mul hγ hg isSchwartzFn_sqrtMaxwellian hh)).congr
    (Filter.Eventually.of_forall fun v => ?_)
  simp only [Pi.add_apply, linOp_eq_nonlinOp, add_mul]

/-- Additivity of `L_µ` on Schwartz functions. -/
theorem linOp_add_schwartz (hγ : 0 ≤ γ) {g h : Vel 3 → ℝ} (hg : IsSchwartzFn g)
    (hh : IsSchwartzFn h) (v : Vel 3) :
    linOp γ 1 0 (3 / 5) (fun w => g w + h w) v = linOp γ 1 0 (3 / 5) g v +
      linOp γ 1 0 (3 / 5) h v := by
  have hsg : IsSchwartzFn fun w => sqrtMaxwellian (0 : Vel 3) (3 / 5) w * g w :=
    isSchwartzFn_mul isSchwartzFn_sqrtMaxwellian hg
  have hsh : IsSchwartzFn fun w => sqrtMaxwellian (0 : Vel 3) (3 / 5) w * h w :=
    isSchwartzFn_mul isSchwartzFn_sqrtMaxwellian hh
  have hM : IsSchwartzFn (maxwellian 1 (0 : Vel 3) (3 / 5)) := isSchwartzFn_mu
  have e : (fun w => sqrtMaxwellian (0 : Vel 3) (3 / 5) w * (g w + h w)) =
      (fun w => sqrtMaxwellian 0 (3 / 5) w * g w) +
        fun w => sqrtMaxwellian 0 (3 / 5) w * h w := by
    funext w; simp only [Pi.add_apply]; ring
  simp only [linOp, e, collision_add_right hγ hM hsg hsh, collision_add_left hγ hsg hsh hM,
    Pi.add_apply]
  ring

/-- **The bilinear bound for `L_µ`** (from Lemma 5.4, `exists_trilinear_schwartz`):
`|∫ (L_µ g) h| ≤ K (‖g‖_σ + ‖g‖_{L²}) ‖h‖_σ`. -/
theorem exists_abs_integral_linOp_mul_le (hγ : 0 ≤ γ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ g h : Vel 3 → ℝ,
    IsSchwartzFn g → IsSchwartzFn h →
      |∫ v, linOp γ 1 0 (3 / 5) g v * h v| ≤
        K * (√(sigmaNormSq γ 1 0 (3 / 5) g) + √(∫ v, g v ^ 2)) *
          √(sigmaNormSq γ 1 0 (3 / 5) h) := by
  obtain ⟨C, hC⟩ := exists_trilinear_schwartz hγ
  set s := sqrtMaxwellian (0 : Vel 3) (3 / 5) with hs
  have hss : IsSchwartzFn s := isSchwartzFn_sqrtMaxwellian
  refine ⟨|C| * (√(∫ v, s v ^ 2) + √(sigmaNormSq γ 1 0 (3 / 5) s)), by positivity,
    fun g h hg hh => ?_⟩
  have e : ∫ v, linOp γ 1 0 (3 / 5) g v * h v =
      (∫ v, nonlinOp γ 0 (3 / 5) s g v * h v) + ∫ v, nonlinOp γ 0 (3 / 5) g s v * h v := by
    rw [← integral_add (integrable_nonlinOp_mul hγ hss hg hh)
      (integrable_nonlinOp_mul hγ hg hss hh)]
    exact integral_congr_ae (Filter.Eventually.of_forall fun v => by
      simp only [linOp_eq_nonlinOp, add_mul, hs])
  have h1 := hC s g h hss hg hh
  have h2 := hC g s h hg hss hh
  set a := √(∫ v, s v ^ 2)
  set b := √(sigmaNormSq γ 1 0 (3 / 5) s)
  set x := √(sigmaNormSq γ 1 0 (3 / 5) g)
  set y := √(∫ v, g v ^ 2)
  set z := √(sigmaNormSq γ 1 0 (3 / 5) h)
  have ha : 0 ≤ a := Real.sqrt_nonneg _
  have hb : 0 ≤ b := Real.sqrt_nonneg _
  have hx : 0 ≤ x := Real.sqrt_nonneg _
  have hy : 0 ≤ y := Real.sqrt_nonneg _
  have hz : 0 ≤ z := Real.sqrt_nonneg _
  rw [e]
  refine (abs_add_le _ _).trans ?_
  have hCa : C * a * x * z ≤ |C| * (a * x * z) := by
    rw [mul_assoc, mul_assoc, ← mul_assoc a]
    exact mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
  have hCb : C * y * b * z ≤ |C| * (y * b * z) := by
    rw [mul_assoc, mul_assoc, ← mul_assoc y]
    exact mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
  have hC0 := abs_nonneg C
  calc _ ≤ C * a * x * z + C * y * b * z := add_le_add h1 h2
    _ ≤ |C| * (a * x * z) + |C| * (y * b * z) := add_le_add hCa hCb
    _ ≤ |C| * (a + b) * (x + y) * z := by
        have : a * x * z + y * b * z ≤ (a + b) * (x + y) * z := by
          nlinarith [mul_nonneg (mul_nonneg ha hy) hz, mul_nonneg (mul_nonneg hb hx) hz]
        nlinarith [mul_le_mul_of_nonneg_left this hC0]

/-- `P_µ` is additive on Schwartz functions. -/
theorem macroProj_add_schwartz {f g : Vel 3 → ℝ} (hf : IsSchwartzFn f) (hg : IsSchwartzFn g)
    (v : Vel 3) : macroProj 0 (3 / 5) (fun w => f w + g w) v =
      macroProj 0 (3 / 5) f v + macroProj 0 (3 / 5) g v := by
  simp only [macroProj, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi1 := Implosion.IsSchwartzFn.integrable_lb (isSchwartzFn_mul hf (isSchwartzFn_macroBasis i))
  have hi2 := Implosion.IsSchwartzFn.integrable_lb (isSchwartzFn_mul hg (isSchwartzFn_macroBasis i))
  have e : ∫ w, (f w + g w) * macroBasis 0 (3 / 5) i w =
      (∫ w, f w * macroBasis 0 (3 / 5) i w) + ∫ w, g w * macroBasis 0 (3 / 5) i w := by
    rw [← integral_add hi1 hi2]
    exact integral_congr_ae (Filter.Eventually.of_forall fun w => by simp only []; ring)
  rw [e, add_mul]

/-- The cutoff errors `(χₙ − 1) g` of a Schwartz `g` are Schwartz. -/
theorem isSchwartzFn_cutoffErr (n : ℕ) (g : 𝓢(Vel 3, ℝ)) : IsSchwartzFn (cutoffErr n g) := by
  have hcs : HasCompactSupport fun v => cutoff n v * g v := (hasCompactSupport_cutoff n).mul_right
  have hsm : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun v => cutoff n v * g v :=
    (contDiff_cutoff n).mul (g.smooth ⊤)
  refine ⟨hcs.toSchwartzMap hsm - g, funext fun v => ?_⟩
  change cutoff n v * g v - g v = cutoffErr n g v
  rw [cutoffErr]; ring

/-- `‖(χₙ − 1) g‖²_{σ,µ} → 0` for Schwartz `g` (from `landauDissNormSq_le_H1` and
`tendsto_integral_weight_cutoffErr`). -/
theorem tendsto_sqrt_sigmaNormSq_cutoffErr (hγ : 0 ≤ γ) (g : 𝓢(Vel 3, ℝ)) :
    Filter.Tendsto (fun n => √(sigmaNormSq γ 1 0 (3 / 5) (cutoffErr n g))) Filter.atTop
      (nhds 0) := by
  obtain ⟨C, hC, hH1⟩ := landauDissNormSq_le_H1 hγ
  have hp : (0 : ℝ) ≤ γ + 2 := by linarith
  have hb : ∀ n, sigmaNormSq γ 1 0 (3 / 5) (cutoffErr n g) ≤
      C * ∫ v, cutoffErrH1 (γ + 2) n g v := by
    intro n
    have h1 := hH1 _ (isSchwartzFn_cutoffErr n g)
    have h2 : ∫⁻ v, ENNReal.ofReal (bracket v ^ (γ + 2) * (cutoffErr n g v ^ 2 +
        ‖fderiv ℝ (cutoffErr n g) v‖ ^ 2)) ≤ ∫⁻ v, ENNReal.ofReal (cutoffErrH1 (γ + 2) n g v) :=
      lintegral_mono fun v => ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
        (bracket_rpow_le_one_add_norm hp v) (by positivity))
    rw [← ofReal_integral_eq_lintegral_ofReal (integrable_cutoffErrH1 g hp n)
      (Filter.Eventually.of_forall fun v => by
        simp only [Pi.zero_apply, cutoffErrH1]; positivity)] at h2
    have h3 := h1.trans (mul_le_mul_of_nonneg_left h2 (zero_le : (0 : ℝ≥0∞) ≤ _))
    rw [landauDissNormSq_eq_sigmaNormSq hγ (isSchwartzFn_cutoffErr n g),
      ← ENNReal.ofReal_mul hC.le] at h3
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC.le (integral_nonneg fun v => by
      simp only [cutoffErrH1]; positivity))).1 h3
  have ht : Filter.Tendsto (fun n => sigmaNormSq γ 1 0 (3 / 5) (cutoffErr n g)) Filter.atTop
      (nhds 0) := by
    refine squeeze_zero (fun n => sigmaNormSq_nonneg γ _) hb ?_
    simpa using (tendsto_integral_weight_cutoffErr g hp).const_mul C
  simpa using ht.sqrt

/-- **Density step for Guo's coercivity**: `GuoCoercive` (stated on `C²_c`) at the Maxwellian
`µ = M_{1,0,3/5}` extends to Schwartz functions. Approximate `g` by `gₙ = χₙ g = g + eₙ`
(`cutoff`, `cutoffErr`): `gₙ ∈ C^∞_c`, and `eₙ → 0` in `‖·‖_{σ,µ}` (weighted `H¹` convergence,
`tendsto_sqrt_sigmaNormSq_cutoffErr`) and in `L²`. Then
* `‖(I − P_µ)gₙ‖_σ → ‖(I − P_µ)g‖_σ` by the triangle inequality for `‖·‖_σ`
  (`sqrt_sigmaNormSq_add_le`) and `‖(I − P_µ)eₙ‖_σ ≤ ‖eₙ‖_σ + Σᵢ |⟨eₙ, eᵢ⟩|‖eᵢ‖_σ`;
* `∫ (L_µ gₙ) gₙ → ∫ (L_µ g) g` by the bilinear bound
  `|∫ (L_µ a) b| ≲ (‖a‖_σ + ‖a‖_{L²})‖b‖_σ` (`exists_abs_integral_linOp_mul_le`, from Lemma 5.4,
  `L_µ a = N(µ^{1/2}, a) + N(a, µ^{1/2})`).
This avoids the weak form `∫ (L_µ g) g = −𝒟(g, g)` for Schwartz `g`. -/
theorem GuoCoercive.coercive_schwartz {δ : ℝ} (hγ : 0 ≤ γ) (h : GuoCoercive 3 γ δ) {g : Vel 3 → ℝ}
    (hg : IsSchwartzFn g) :
    δ * sigmaNormSq γ 1 0 (3 / 5) (fun v => g v - macroProj 0 (3 / 5) g v) ≤
      -∫ v, linOp γ 1 0 (3 / 5) g v * g v := by
  obtain ⟨φ, rfl⟩ := hg
  have hg : IsSchwartzFn ⇑φ := ⟨φ, rfl⟩
  set e : ℕ → Vel 3 → ℝ := fun n => cutoffErr n φ with he_def
  have he : ∀ n, IsSchwartzFn (e n) := fun n => isSchwartzFn_cutoffErr n φ
  set gn : ℕ → Vel 3 → ℝ := fun n v => φ v + e n v with hgn_def
  have hgnS : ∀ n, IsSchwartzFn (gn n) := fun n => by
    obtain ⟨ψ, hψ⟩ := he n
    exact ⟨φ + ψ, by funext v; simp [hgn_def, hψ]⟩
  have hgn_eq : ∀ n, gn n = fun v => cutoff n v * φ v := fun n => by
    funext v; simp only [hgn_def, he_def]; rw [cutoff_mul_eq]
  -- Guo's coercivity for the approximants
  have key : ∀ n, δ * sigmaNormSq γ 1 0 (3 / 5) (fun v => gn n v - macroProj 0 (3 / 5) (gn n) v)
      ≤ -∫ v, linOp γ 1 0 (3 / 5) (gn n) v * gn n v := by
    intro n
    have hC2 : ContDiff ℝ 2 (gn n) := by
      rw [hgn_eq]
      have := contDiff_infty.1 ((contDiff_cutoff n).mul (φ.smooth ⊤)) 2
      exact_mod_cast this
    have hcs : HasCompactSupport (gn n) := by
      rw [hgn_eq]; exact (hasCompactSupport_cutoff n).mul_right
    exact h.coercive_maxwellian zero_le_one (by norm_num) 0 hC2 hcs
  -- convergence of the error
  have tσ := tendsto_sqrt_sigmaNormSq_cutoffErr hγ φ
  have hφ2 : Integrable fun v => φ v ^ 2 := by
    obtain ⟨j, -⟩ := integrable_weight_mul_sq_and_sq_schwartz φ (p := 0) le_rfl
    simpa only [rpow_zero, one_mul] using j
  have tL2 : Filter.Tendsto (fun n => √(∫ v, e n v ^ 2)) Filter.atTop (nhds 0) := by
    simpa using (tendsto_integral_cutoffErr_sq φ.continuous hφ2).sqrt
  have tc : ∀ i : HydroIdx 3, Filter.Tendsto
      (fun n => ∫ w, e n w * macroBasis 0 (3 / 5) i w) Filter.atTop (nhds 0) := fun i =>
    tendsto_integral_cutoffErr_mul φ.continuous
      (Implosion.IsSchwartzFn.integrable_lb (isSchwartzFn_macroBasis i)).aestronglyMeasurable
      (Implosion.IsSchwartzFn.integrable_lb (isSchwartzFn_mul hg (isSchwartzFn_macroBasis i)))
  -- the left side
  set A : ℕ → Vel 3 → ℝ := fun n v => gn n v - macroProj 0 (3 / 5) (gn n) v with hA_def
  set A0 : Vel 3 → ℝ := fun v => φ v - macroProj 0 (3 / 5) φ v with hA0_def
  set D : ℕ → Vel 3 → ℝ := fun n v => e n v - macroProj 0 (3 / 5) (e n) v with hD_def
  have hmicro : ∀ {f : Vel 3 → ℝ}, IsSchwartzFn f →
      IsSchwartzFn fun v => f v - macroProj 0 (3 / 5) f v := fun hf => by
    rw [← refProjMicro_eq]; exact isSchwartzFn_refProjMicro hf
  have hAS : ∀ n, IsSchwartzFn (A n) := fun n => hmicro (hgnS n)
  have hA0S : IsSchwartzFn A0 := hmicro hg
  have hDS : ∀ n, IsSchwartzFn (D n) := fun n => hmicro (he n)
  have hAeq : ∀ n, A n = A0 + D n := fun n => by
    funext v
    simp only [hA_def, hA0_def, hD_def, Pi.add_apply, hgn_def,
      macroProj_add_schwartz hg (he n) v]
    ring
  have hA0eq : ∀ n, A0 = A n + fun v => -1 * D n v := fun n => by
    rw [hAeq n]; funext v; simp only [Pi.add_apply]; ring
  have hDle : ∀ n, √(sigmaNormSq γ 1 0 (3 / 5) (D n)) ≤
      √(sigmaNormSq γ 1 0 (3 / 5) (e n)) + ∑ i, |∫ w, e n w * macroBasis 0 (3 / 5) i w| *
        √(sigmaNormSq γ 1 0 (3 / 5) (macroBasis 0 (3 / 5) i)) := fun n =>
    sqrt_sigmaNormSq_micro_le hγ (he n)
  have tD : Filter.Tendsto (fun n => √(sigmaNormSq γ 1 0 (3 / 5) (D n))) Filter.atTop
      (nhds 0) := by
    refine squeeze_zero (fun n => Real.sqrt_nonneg _) hDle ?_
    have t2 : Filter.Tendsto (fun n => ∑ i, |∫ w, e n w * macroBasis 0 (3 / 5) i w| *
        √(sigmaNormSq γ 1 0 (3 / 5) (macroBasis 0 (3 / 5) i))) Filter.atTop (nhds 0) := by
      have := tendsto_finsetSum (Finset.univ : Finset (HydroIdx 3)) fun i _ =>
        ((tc i).abs).mul_const (√(sigmaNormSq γ 1 0 (3 / 5) (macroBasis 0 (3 / 5) i)))
      simpa using this
    simpa using tσ.add t2
  have tA : Filter.Tendsto (fun n => √(sigmaNormSq γ 1 0 (3 / 5) (A n))) Filter.atTop
      (nhds √(sigmaNormSq γ 1 0 (3 / 5) A0)) := by
    rw [← tendsto_sub_nhds_zero_iff]
    refine squeeze_zero_norm (fun n => ?_) tD
    rw [Real.norm_eq_abs, abs_le]
    have h1 := sqrt_sigmaNormSq_add_le hγ hA0S (hDS n)
    have h2 := sqrt_sigmaNormSq_add_le hγ (hAS n)
      (isSchwartzFn_const_mul (hDS n) (-1))
    rw [← hAeq n] at h1
    rw [← hA0eq n, sqrt_sigmaNormSq_const_mul] at h2
    norm_num at h2
    constructor <;> linarith
  have tL : Filter.Tendsto (fun n => δ * sigmaNormSq γ 1 0 (3 / 5) (A n)) Filter.atTop
      (nhds (δ * sigmaNormSq γ 1 0 (3 / 5) A0)) := by
    have := (tA.pow 2).const_mul δ
    simpa only [Real.sq_sqrt (sigmaNormSq_nonneg γ _)] using this
  -- the right side
  obtain ⟨K, hK0, hK⟩ := exists_abs_integral_linOp_mul_le hγ
  set R : ℕ → ℝ := fun n => ∫ v, linOp γ 1 0 (3 / 5) (gn n) v * gn n v with hR_def
  set R0 : ℝ := ∫ v, linOp γ 1 0 (3 / 5) φ v * φ v with hR0_def
  have hReq : ∀ n, R n - R0 = (∫ v, linOp γ 1 0 (3 / 5) φ v * e n v) +
      ∫ v, linOp γ 1 0 (3 / 5) (e n) v * gn n v := by
    intro n
    have hpt : ∀ v, linOp γ 1 0 (3 / 5) (gn n) v * gn n v = linOp γ 1 0 (3 / 5) φ v * φ v +
        (linOp γ 1 0 (3 / 5) φ v * e n v + linOp γ 1 0 (3 / 5) (e n) v * gn n v) := by
      intro v
      rw [show gn n = fun w => φ w + e n w from rfl, linOp_add_schwartz hγ hg (he n) v]
      ring
    simp only [hR_def, hR0_def, hpt]
    have i1 := integrable_linOp_mul hγ hg hg
    have i2 := integrable_linOp_mul hγ hg (he n)
    have i3 := integrable_linOp_mul hγ (he n) (hgnS n)
    have i23 : Integrable fun v => linOp γ 1 0 (3 / 5) φ v * e n v +
        linOp γ 1 0 (3 / 5) (e n) v * gn n v := i2.add i3
    rw [integral_add i1 i23, integral_add i2 i3]
    ring
  set sφ := √(sigmaNormSq γ 1 0 (3 / 5) φ)
  set lφ := √(∫ v, φ v ^ 2)
  have hRb : ∀ n, ‖R n - R0‖ ≤ K * (sφ + lφ) * √(sigmaNormSq γ 1 0 (3 / 5) (e n)) +
      K * (√(sigmaNormSq γ 1 0 (3 / 5) (e n)) + √(∫ v, e n v ^ 2)) *
        (sφ + √(sigmaNormSq γ 1 0 (3 / 5) (e n))) := by
    intro n
    rw [hReq n, Real.norm_eq_abs]
    refine (abs_add_le _ _).trans (add_le_add (hK _ _ hg (he n)) ?_)
    refine (hK _ _ (he n) (hgnS n)).trans ?_
    have := sqrt_sigmaNormSq_add_le hγ hg (he n)
    gcongr
    exact this
  have tR : Filter.Tendsto R Filter.atTop (nhds R0) := by
    rw [← tendsto_sub_nhds_zero_iff]
    refine squeeze_zero_norm hRb ?_
    have := ((tσ.const_mul (K * (sφ + lφ))).add
      (((tσ.add tL2).const_mul K).mul (tσ.const_add sφ)))
    simpa using this
  exact le_of_tendsto_of_tendsto' tL tR.neg key

/-- **`LandauCoercive` from Guo's coercivity** (`Landau.GuoCoercive`, via
`GuoCoercive.coercive_maxwellian` at `θ = 3/5` and the density step). -/
theorem landauCoercive_of_guo {δ : ℝ} (hγ : 0 ≤ γ) (h : GuoCoercive 3 γ δ) : LandauCoercive γ := by
  refine ⟨δ, h.pos, fun g hg => ?_⟩
  have key := GuoCoercive.coercive_schwartz hγ h hg
  rw [landauDissNormSq_eq_sigmaNormSq hγ (isSchwartzFn_refProjMicro hg),
    ENNReal.toReal_ofReal (sigmaNormSq_nonneg γ _), refProjMicro_eq]
  have e : ∫ v, (√(mu v))⁻¹ * (collision γ mu (fun w => √(mu w) * g w) v +
      collision γ (fun w => √(mu w) * g w) mu v) * g v =
      ∫ v, linOp γ 1 0 (3 / 5) g v * g v := rfl
  rw [e]
  linarith

/-- **`LandauTrilinear` from Lemma 5.4** (`Landau.exists_abs_integral_nonlinOp_mul_le`, through the
density step). -/
theorem landauTrilinear_of_le (hγ : 0 ≤ γ) : LandauTrilinear γ := by
  obtain ⟨C, hC⟩ := exists_trilinear_schwartz hγ
  refine ⟨max C 1, by positivity, fun f g h hf hg hh => ?_⟩
  have key := hC f g h hf hg hh
  have e : ∫ v, (√(mu v))⁻¹ * collision γ (fun w => √(mu w) * f w)
      (fun w => √(mu w) * g w) v * h v = ∫ v, nonlinOp γ 0 (3 / 5) f g v * h v := rfl
  rw [e, l2Norm_eq_sqrt_integral hf, l2Norm_eq_sqrt_integral hg,
    landauDissNormSq_eq_sigmaNormSq hγ hf, landauDissNormSq_eq_sigmaNormSq hγ hg,
    landauDissNormSq_eq_sigmaNormSq hγ hh, ENNReal.toReal_ofReal (sigmaNormSq_nonneg γ _),
    ENNReal.toReal_ofReal (sigmaNormSq_nonneg γ _), ENNReal.toReal_ofReal (sigmaNormSq_nonneg γ _)]
  refine key.trans ?_
  have a := Real.sqrt_nonneg (∫ v, f v ^ 2)
  have b := Real.sqrt_nonneg (sigmaNormSq γ 1 0 (3 / 5) g)
  have c := Real.sqrt_nonneg (sigmaNormSq γ 1 0 (3 / 5) h)
  have d := Real.sqrt_nonneg (sigmaNormSq γ 1 0 (3 / 5) f)
  have e2 := Real.sqrt_nonneg (∫ v, g v ^ 2)
  have hC1 : C ≤ max C 1 := le_max_left _ _
  have hm : 0 ≤ max C 1 := by positivity
  calc C * √(∫ v, f v ^ 2) * √(sigmaNormSq γ 1 0 (3 / 5) g) * √(sigmaNormSq γ 1 0 (3 / 5) h)
      ≤ max C 1 * (√(∫ v, f v ^ 2) * √(sigmaNormSq γ 1 0 (3 / 5) g)) *
          √(sigmaNormSq γ 1 0 (3 / 5) h) := by
        rw [← mul_assoc]; gcongr
    _ ≤ _ := by gcongr; nlinarith [mul_nonneg d e2]

/-! ### The instance -/

/-- **The Landau operator as a `CollisionOperator`** (for `γ ≥ 0`), given Guo's coercivity and
trilinear estimate at `µ`. -/
def landau (γ : ℝ) (hγ : 0 ≤ γ) (hc : LandauCoercive γ) (ht : LandauTrilinear γ) :
    CollisionOperator where
  Q := collision γ
  γ := γ
  schwartz := fun hf hg => collision_schwartz hγ hf hg
  schwartz_continuous := collision_schwartz_continuous hγ
  gamma_continuous := collision_gamma_continuous hγ
  add_left := fun hf₁ hf₂ hg => collision_add_left hγ hf₁ hf₂ hg
  smul_left := fun c f g _ _ => by
    funext v
    have h := collision_const_mul γ c 1 f g v
    simp only [one_mul, mul_one] at h
    simpa [Pi.smul_def] using h
  add_right := fun hf hg₁ hg₂ => collision_add_right hγ hf hg₁ hg₂
  smul_right := fun c f g _ _ => by
    funext v
    have h := collision_const_mul γ 1 c f g v
    simp only [one_mul] at h
    simpa [Pi.smul_def] using h
  dilation := fun {f g} _ _ l hl v => by
    rw [collision_comp_smul γ hl f g v]; norm_num
  translation := fun {f g} _ _ u v => collision_comp_add_right γ f g u v
  rotation := fun hf hg R v => collision_rotation hγ hf hg R v
  maxwellian_self := fun ρ u θ hθ => collision_maxwellian_self (by linarith) hθ ρ u
  mass := fun hf hg => integral_collision hγ hf hg
  conservation := fun hf hg ψ hψ => integral_collision_symm_mul hγ hf hg ψ hψ
  dissNormSq := landauDissNormSq γ
  gain := γ + 2
  dissNormSq_lt_top := fun hg => landauDissNormSq_lt_top hγ hg
  dissNormSq_smul := landauDissNormSq_smul γ
  dissNorm_add_le := fun hf hg => landauDissNorm_add_le_schwartz hγ hf hg
  gain_le_dissNormSq := landau_gain_le hγ
  dissNormSq_le_H1 := landauDissNormSq_le_H1 hγ
  coercive := hc
  trilinear := ht

variable {hγ : 0 ≤ γ} {hc : LandauCoercive γ} {ht : LandauTrilinear γ}

/-- `(landau γ hγ hc ht).Q` equals `collision γ`. -/
@[simp] theorem landau_Q : (landau γ hγ hc ht).Q = collision γ := rfl

/-- `(landau γ hγ hc ht).γ` equals `γ`. -/
@[simp] theorem landau_γ : (landau γ hγ hc ht).γ = γ := rfl

/-- `(landau γ hγ hc ht).gain` equals `γ + 2`. -/
@[simp] theorem landau_gain : (landau γ hγ hc ht).gain = γ + 2 := rfl

/-- `(landau γ hγ hc ht).dissNormSq` equals `landauDissNormSq γ`. -/
@[simp] theorem landau_dissNormSq : (landau γ hγ hc ht).dissNormSq = landauDissNormSq γ := rfl

/-- **Transport admissibility for Landau** (BCGJVY Lemma 6.1): holds for every admissible
`(γ, r)` (`gain = γ + 2 > 3`, `r < 3 − √3 < 4/3`). -/
theorem landau_transportAdmissible {r : ℝ} (h : Admissible γ r) :
    TransportAdmissible (landau γ hγ hc ht) r :=
  transportAdmissible_of_landauType rfl h.one_lt_γ h.le_two h.one_lt_r h.r_lt_four_thirds

/-- The coercivity constant `C̄_γ` of Lemma 6.4 (chosen from `LandauCoercive`). -/
def LandauCoercive.const (hc : LandauCoercive γ) : ℝ := Classical.choose hc

/-- If `LandauCoercive γ`, then `hc.const` is positive. -/
theorem LandauCoercive.const_pos (hc : LandauCoercive γ) : 0 < hc.const :=
  (Classical.choose_spec hc).1

/-- If `LandauCoercive γ`, then for every `g`, if `g` is a Schwartz function, then `∫ v, (√(mu
v))⁻¹ * (collision γ mu (fun w => √(mu w) * g w) v + collision γ (fun w => √(mu w) * g w) mu v) *
g v` is bounded above by `-hc.const * (landauDissNormSq γ (refProjMicro g)).toReal`. -/
theorem LandauCoercive.spec (hc : LandauCoercive γ) : ∀ g, IsSchwartzFn g →
    ∫ v, (√(mu v))⁻¹ * (collision γ mu (fun w => √(mu w) * g w) v +
      collision γ (fun w => √(mu w) * g w) mu v) * g v ≤
        -hc.const * (landauDissNormSq γ (refProjMicro g)).toReal :=
  (Classical.choose_spec hc).2

end KineticTheory.Landau.Implosion

end
