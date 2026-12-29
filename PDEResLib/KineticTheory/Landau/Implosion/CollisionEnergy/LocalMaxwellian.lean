import PDEResLib.KineticTheory.Landau.Schwartz.Conservation
import PDEResLib.KineticTheory.Landau.Operator.KernelHessian
import PDEResLib.KineticTheory.Implosion.Bootstrap.Setup.LinBasis
import PDEResLib.KineticTheory.Implosion.Calculus.ScalingTransfer
import PDEResLib.KineticTheory.Implosion.Calculus.SymbolCalculus

/-!
# The Landau operator at a local Maxwellian: Lemma 5.1, Corollary 5.3 (BCGJVY §5)

BCGJVY = Bedrossian–Chen–Gualdani–Ji–Vicol–Yang, arXiv 2602.05981. Schwartz-level material,
upstream of `Instance.lean` (which imports it).

* Guo's σ-norm at the reference Gaussian `landauDissNormSq` and `κ₂ = 5/6` (`kappa2`), with
  `landauDissNormSq_smul` and the lower bound `landauDiss_integrand_ge` (moved here from
  `Instance.lean`);
* `ringV c u V = (V − u)/c` (`V̊`), `M1loc` (`M₁`), `Mloc` (`M = µ(V̊)`), `sigmaForm` (the matrix
  `Σ` (5.1a) as a quadratic form), `LamLoc` (`Λ`, (5.7)), `sigmaLocSq` (the σ-norm (2.28)),
  `wL2` (`‖⟨V̊⟩^{−N} f‖_{L²}`), `lamL2`;
* `diffMatrix_sqrtM1_le`, `diffMatrix_M_comparable`, `deriv_diffMatrix_sqrtM1_le`: Lemma 5.1,
  (5.2a), (5.2b), (5.3) (with `j = 0`);
* `sigmaLocSq_comparable`: Corollary 5.3, (5.8);
* Schwartz functions in the reference variables, decay, integration by parts without compact
  support.
-/

open MeasureTheory Real Set Finset
open scoped RealInnerProductSpace ENNReal SchwartzMap

noncomputable section

open PDEResLib (bracket bracket_le_one_add bracket_pos continuous_bracket one_add_norm_le_bracket
  one_le_bracket)

namespace KineticTheory.Landau.Implosion

open KineticTheory.Implosion

/-- `κ₂ = 5/6`, the inverse variance of `µ = (κ₂/π)^{3/2} e^{−κ₂|v|²}` (BCGJVY (2.16)). -/
def kappa2 : ℝ := 5 / 6

/-- **Guo's σ-norm at the reference Gaussian** (BCGJVY (2.28) at `C̄_s = 1`, `Ū = 0`):
`‖g‖²_{σ,µ} = ∫ ⟪A[µ]∇g, ∇g⟫ + κ₂² ⟪A[µ](v) v, v⟫ g²`. -/
def landauDissNormSq (γ : ℝ) (g : Vel 3 → ℝ) : ℝ≥0∞ :=
  ∫⁻ v, ENNReal.ofReal (⟪diffMatrix γ mu v (gradient g v), gradient g v⟫ +
    kappa2 ^ 2 * ⟪diffMatrix γ mu v v, v⟫ * g v ^ 2)

/-- `landauDissNormSq γ (c • g)` equals `ENNReal.ofReal (c ^ 2) * landauDissNormSq γ g`. -/
theorem landauDissNormSq_smul (γ c : ℝ) (g : Vel 3 → ℝ) :
    landauDissNormSq γ (c • g) = ENNReal.ofReal (c ^ 2) * landauDissNormSq γ g := by
  unfold landauDissNormSq
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun v ↦ ?_
  have hg : gradient (c • g) v = c • gradient g v := gradient_const_mul c g v
  rw [← ENNReal.ofReal_mul (sq_nonneg c), hg, diffMatrix_smul_right]
  congr 1
  simp only [Pi.smul_apply, smul_eq_mul, real_inner_smul_left, real_inner_smul_right]
  ring

/-- The lower bound of the σ-integrand: `c(|ξ|² + κ₂²⟨v⟩^γ|v|² a²) ≤ ⟪A[µ]ξ, ξ⟫ +
κ₂²⟪A[µ]v, v⟫ a²` (`A[µ] ⪰ cΣ`, BCGJVY Lemma 5.1). -/
theorem landauDiss_integrand_ge (hγ : 0 ≤ γ) : ∃ c : ℝ, 0 < c ∧ ∀ (v ξ : Vel 3) (a : ℝ),
    c * (‖ξ‖ ^ 2 + kappa2 ^ 2 * ((1 + ‖v‖) ^ γ * ‖v‖ ^ 2 * a ^ 2)) ≤
      ⟪diffMatrix γ mu v ξ, ξ⟫ + kappa2 ^ 2 * ⟪diffMatrix γ mu v v, v⟫ * a ^ 2 := by
  obtain ⟨c, hc, hlow⟩ := exists_inner_diffMatrix_maxwellian_ge (d := 3) (by norm_num) hγ
    (ρ := 1) one_pos (θ := 3 / 5) (by norm_num) 0
  have hlow' : ∀ v ξ, c * sigmaForm 0 γ v ξ ≤ ⟪diffMatrix γ mu v ξ, ξ⟫ := hlow
  refine ⟨c, hc, fun v ξ a ↦ ?_⟩
  have h1 : c * ‖ξ‖ ^ 2 ≤ ⟪diffMatrix γ mu v ξ, ξ⟫ := by
    refine le_trans ?_ (hlow' v ξ)
    have h := le_sigmaForm (u := (0 : Vel 3)) (γ := γ) v ξ
    simp only [sub_zero] at h
    have hW : 1 ≤ (1 + ‖v‖) ^ γ := one_le_rpow (by linarith [norm_nonneg v]) hγ
    have : ‖ξ‖ ^ 2 ≤ (1 + ‖v‖) ^ γ * ‖ξ‖ ^ 2 := le_mul_of_one_le_left (by positivity) hW
    nlinarith
  have h2 : c * ((1 + ‖v‖) ^ γ * ‖v‖ ^ 2) ≤ ⟪diffMatrix γ mu v v, v⟫ := by
    refine le_trans (le_of_eq ?_) (hlow' v v)
    have h := sigmaForm_radial (u := (0 : Vel 3)) (γ := γ) 1 v
    simp only [sub_zero, one_smul, one_pow, one_mul] at h
    rw [h]
  have hk : 0 ≤ kappa2 ^ 2 * a ^ 2 := by positivity
  nlinarith [mul_le_mul_of_nonneg_left h2 hk]

/-! ### Local Maxwellians -/

/-- `V̊ = (V − u)/c` (2.15). -/
def ringV (c : ℝ) (u V : Vel 3) : Vel 3 := c⁻¹ • (V - u)

/-- `M₁ = M_{1,u,(3/5)c²}` (2.17a). -/
def M1loc (c : ℝ) (u : Vel 3) : Vel 3 → ℝ := maxwellian 1 u (3 / 5 * c ^ 2)

/-- `M = M_{c³,u,(3/5)c²} = µ(V̊)` (2.17). -/
def Mloc (c : ℝ) (u : Vel 3) : Vel 3 → ℝ := maxwellian (c ^ 3) u (3 / 5 * c ^ 2)

/-- The matrix `Σ = c^{γ+5}(⟨V̊⟩^γ Π_{V̊} + ⟨V̊⟩^{γ+2}(I − Π_{V̊}))` (5.1a), as the quadratic form
`ξ ↦ ξᵀΣξ`. -/
def sigmaForm (γ c : ℝ) (u V ξ : Vel 3) : ℝ :=
  c ^ (γ + 5) * (bracket (ringV c u V) ^ γ * (‖ξ‖ ^ 2 - ⟪perpProj (ringV c u V) ξ, ξ⟫) +
    bracket (ringV c u V) ^ (γ + 2) * ⟪perpProj (ringV c u V) ξ, ξ⟫)

/-- `Λ = c^{γ+3} ⟨V̊⟩^{γ+2}` (5.7). -/
def LamLoc (γ c : ℝ) (u V : Vel 3) : ℝ := c ^ (γ + 3) * bracket (ringV c u V) ^ (γ + 2)

/-- The local σ-norm (2.28): `‖g‖²_σ = c^{γ+6} ‖g(u + c ·)‖²_{σ,µ}`. -/
def sigmaLocSq (γ c : ℝ) (u : Vel 3) (g : Vel 3 → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (c ^ (γ + 6)) * landauDissNormSq γ fun W ↦ g (u + c • W)

/-- `‖g‖_σ`. -/
def sigmaLoc (γ c : ℝ) (u : Vel 3) (g : Vel 3 → ℝ) : ℝ := √(sigmaLocSq γ c u g).toReal

/-- `‖⟨V̊⟩^{−N} f‖_{L²(dV)}`. -/
def wL2 (N c : ℝ) (u : Vel 3) (f : Vel 3 → ℝ) : ℝ :=
  √(∫⁻ V, ENNReal.ofReal (bracket (ringV c u V) ^ (-(2 * N)) * f V ^ 2)).toReal

/-- `‖Λ^{1/2} g‖_{L²(dV)}`. -/
def lamL2 (γ c : ℝ) (u : Vel 3) (g : Vel 3 → ℝ) : ℝ :=
  √(∫⁻ V, ENNReal.ofReal (LamLoc γ c u V * g V ^ 2)).toReal

/-! ### Lemma 5.1 and Corollary 5.3 -/

variable {γ : ℝ}

/-! #### Auxiliary: scaling to the reference variables, Schwartz decay, integration by parts

The local quantities at `(c, u)` are reduced to the reference Gaussian `µ = M_{1,0,3/5}` by the
change of variables `V = u + c W` (`diffMatrix_eq_ref`, `drift_eq_ref`, `sigmaForm_eq_ref`,
`integral_ref_le_wL2`), where the generic bounds of `KineticTheory/Landau/Trilinear/Main.lean`
apply. -/

/-- If `c ≠ 0`, then `ringV c u (u + c • x)` equals `x`. -/
theorem ringV_add_smul {c : ℝ} (hc : c ≠ 0) (u x : Vel 3) : ringV c u (u + c • x) = x := by
  simp [ringV, smul_smul, inv_mul_cancel₀ hc]

/-- If `c ≠ 0`, then `u + c • ringV c u V` equals `V`. -/
theorem add_smul_ringV {c : ℝ} (hc : c ≠ 0) (u V : Vel 3) : u + c • ringV c u V = V := by
  simp [ringV, smul_smul, mul_inv_cancel₀ hc]

/-- `ringV 1 0 x` equals `x`. -/
theorem ringV_one_zero (x : Vel 3) : ringV 1 0 x = x := by simp [ringV]

/-- If `0 < c`, then `(c ^ 2) ^ ((3 : ℝ) / 2)` equals `c ^ 3`. -/
theorem rpow_three_halves_sq {c : ℝ} (hc : 0 < c) : (c ^ 2) ^ ((3 : ℝ) / 2) = c ^ 3 := by
  rw [← Real.rpow_natCast c 2, ← Real.rpow_mul hc.le]; norm_num

/-- If `0 < c`, then `M1loc c u (u + c • x)` equals `(c ^ 3)⁻¹ * mu x`. -/
theorem M1loc_add_smul {c : ℝ} (hc : 0 < c) (u x : Vel 3) :
    M1loc c u (u + c • x) = (c ^ 3)⁻¹ * mu x := by
  simp only [M1loc, mu, maxwellian, add_sub_cancel_left, sub_zero, norm_smul, Real.norm_eq_abs,
    abs_of_pos hc, one_mul]
  have h1 : (2 * π * (3 / 5 * c ^ 2)) ^ (-((3 : ℕ) : ℝ) / 2) =
      (c ^ 3)⁻¹ * (2 * π * (3 / 5)) ^ (-((3 : ℕ) : ℝ) / 2) := by
    rw [show 2 * π * (3 / 5 * c ^ 2) = (2 * π * (3 / 5)) * c ^ 2 by ring,
      Real.mul_rpow (by positivity) (by positivity), mul_comm]
    congr 1
    rw [show (-((3 : ℕ) : ℝ) / 2) = -((3 : ℝ) / 2) by push_cast; ring,
      Real.rpow_neg (by positivity),
      rpow_three_halves_sq hc]
  have h2 : -(c * ‖x‖) ^ 2 / (2 * (3 / 5 * c ^ 2)) = -‖x‖ ^ 2 / (2 * (3 / 5)) := by
    field_simp
  rw [h1, h2]; ring

/-- If `0 < c`, then `Mloc c u (u + c • x)` equals `mu x`. -/
theorem Mloc_add_smul {c : ℝ} (hc : 0 < c) (u x : Vel 3) : Mloc c u (u + c • x) = mu x := by
  have h := M1loc_add_smul hc u x
  simp only [M1loc, maxwellian] at h
  simp only [Mloc, maxwellian]
  rw [mul_assoc, mul_assoc] at *
  rw [one_mul] at h
  rw [h, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]

/-- If `0 < c`, then `√(M1loc c u (u + c • x))` equals `√((c ^ 3)⁻¹) * √(mu x)`. -/
theorem sqrt_M1loc_add_smul {c : ℝ} (hc : 0 < c) (u x : Vel 3) :
    √(M1loc c u (u + c • x)) = √((c ^ 3)⁻¹) * √(mu x) := by
  rw [M1loc_add_smul hc, Real.sqrt_mul (by positivity)]

/-- Scaling of `A[F]` to the reference variables. -/
theorem diffMatrix_eq_ref {c : ℝ} (hc : 0 < c) (u : Vel 3) (F : Vel 3 → ℝ) (V e : Vel 3) :
    diffMatrix γ F V e =
      c ^ (γ + 5) • diffMatrix γ (fun x ↦ F (u + c • x)) (ringV c u V) e := by
  have h := diffMatrix_affine (γ := γ) u hc F (ringV c u V) e
  rw [add_smul_ringV hc.ne'] at h
  rw [h, Implosion.pow_three_mul_rpow hc]; ring_nf

/-- `sigmaForm γ c u V ξ` equals `c ^ (γ + 5) * sigmaForm γ 1 0 (ringV c u V) ξ`. -/
theorem sigmaForm_eq_ref (c : ℝ) (u V ξ : Vel 3) :
    sigmaForm γ c u V ξ = c ^ (γ + 5) * sigmaForm γ 1 0 (ringV c u V) ξ := by
  simp [sigmaForm, ringV_one_zero]

/-- `⟪perpProj x ξ, ξ⟫` equals the squared norm of `ξ - ⟪ξ, unitDir 0 x⟫ • unitDir 0 x`. -/
theorem inner_perpProj_eq (x ξ : Vel 3) :
    ⟪perpProj x ξ, ξ⟫ = ‖ξ - ⟪ξ, unitDir 0 x⟫ • unitDir 0 x‖ ^ 2 := by
  have h := norm_sq_eq_inner_unitDir_sq_add 0 x ξ
  have : ⟪perpProj x ξ, ξ⟫ = ‖ξ‖ ^ 2 - ⟪ξ, unitDir 0 x⟫ ^ 2 := by
    by_cases hx : x = 0
    · subst hx; simp [perpProj, unitDir]
    have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
    simp only [perpProj, unitDir, sub_zero, inner_sub_left, real_inner_smul_left,
      real_inner_smul_right, real_inner_self_eq_norm_sq]
    rw [real_inner_comm x ξ]; field_simp
  linarith

/-- `sigmaForm γ 1 0 x ξ` equals `bracket x ^ γ * ⟪ξ, unitDir 0 x⟫ ^ 2 + bracket x ^ (γ + 2) * ‖ξ
- ⟪ξ, unitDir 0 x⟫ • unitDir 0 x‖ ^ 2`. -/
theorem sigmaForm_one_zero (x ξ : Vel 3) :
    sigmaForm γ 1 0 x ξ = bracket x ^ γ * ⟪ξ, unitDir 0 x⟫ ^ 2 +
      bracket x ^ (γ + 2) * ‖ξ - ⟪ξ, unitDir 0 x⟫ • unitDir 0 x‖ ^ 2 := by
  have h := norm_sq_eq_inner_unitDir_sq_add 0 x ξ
  simp only [sigmaForm, ringV_one_zero, Real.one_rpow, one_mul, inner_perpProj_eq]
  rw [h]; ring

/-- If `0 ≤ c`, then `sigmaForm γ c u V ξ` is nonnegative. -/
theorem sigmaForm_nonneg_loc (c : ℝ) (hc : 0 ≤ c) (u V ξ : Vel 3) : 0 ≤ sigmaForm γ c u V ξ := by
  rw [sigmaForm_eq_ref, sigmaForm_one_zero]
  have := bracket_pos (ringV c u V)
  positivity

/-- If `0 ≤ γ`, then `sigmaForm γ 1 0 x ξ` is bounded above by `Landau.sigmaForm 0 γ x ξ`. -/
theorem sigmaForm_le_gen (hγ : 0 ≤ γ) (x ξ : Vel 3) :
    sigmaForm γ 1 0 x ξ ≤ Landau.sigmaForm 0 γ x ξ := by
  rw [sigmaForm_one_zero, Landau.sigmaForm, sub_zero]
  have h1 := bracket_le_one_add x
  have h0 := (bracket_pos x).le
  gcongr

/-- If `0 ≤ γ`, then `Landau.sigmaForm 0 γ x ξ` is bounded above by `√2 ^ (γ + 2) * sigmaForm γ 1
0 x ξ`. -/
theorem gen_le_sigmaForm (hγ : 0 ≤ γ) (x ξ : Vel 3) :
    Landau.sigmaForm 0 γ x ξ ≤ √2 ^ (γ + 2) * sigmaForm γ 1 0 x ξ := by
  rw [sigmaForm_one_zero, Landau.sigmaForm, sub_zero]
  have h1 := one_add_norm_le_bracket x
  have h0 := (bracket_pos x).le
  have hs : (1 : ℝ) ≤ √2 := by rw [Real.le_sqrt] <;> norm_num
  have e1 : (1 + ‖x‖) ^ γ ≤ √2 ^ (γ + 2) * bracket x ^ γ := by
    calc (1 + ‖x‖) ^ γ ≤ (√2 * bracket x) ^ γ := by gcongr
      _ = √2 ^ γ * bracket x ^ γ := Real.mul_rpow (by positivity) h0
      _ ≤ √2 ^ (γ + 2) * bracket x ^ γ := by
        gcongr; linarith
  have e2 : (1 + ‖x‖) ^ (γ + 2) ≤ √2 ^ (γ + 2) * bracket x ^ (γ + 2) := by
    calc (1 + ‖x‖) ^ (γ + 2) ≤ (√2 * bracket x) ^ (γ + 2) := by gcongr
      _ = √2 ^ (γ + 2) * bracket x ^ (γ + 2) := Real.mul_rpow (by positivity) h0
  have := sq_nonneg ⟪ξ, unitDir 0 x⟫
  have := sq_nonneg ‖ξ - ⟪ξ, unitDir 0 x⟫ • unitDir 0 x‖
  nlinarith [mul_le_mul_of_nonneg_right e1 (sq_nonneg ⟪ξ, unitDir 0 x⟫),
    mul_le_mul_of_nonneg_right e2 (sq_nonneg ‖ξ - ⟪ξ, unitDir 0 x⟫ • unitDir 0 x‖)]


/-- If `0 ≤ k`, then `fun w : Vel 3 ↦ (1 + ‖w - 0‖) ^ k * mu w` is integrable. -/
theorem integrable_weight_mu (k : ℝ) (hk : 0 ≤ k) :
    Integrable fun w : Vel 3 ↦ (1 + ‖w - 0‖) ^ k * mu w :=
  integrable_weight_center_mul_maxwellian (by norm_num) hk 0

/-- If `0 ≤ k`, then `fun w : Vel 3 ↦ (1 + ‖w - 0‖) ^ k * (‖w - 0‖ ^ 2 * mu w)` is integrable. -/
theorem integrable_weight_sq_mu (k : ℝ) (hk : 0 ≤ k) :
    Integrable fun w : Vel 3 ↦ (1 + ‖w - 0‖) ^ k * (‖w - 0‖ ^ 2 * mu w) := by
  have hc : Continuous mu := continuous_maxwellian
  refine (integrable_weight_mu (k + 2) (by linarith)).mono'
    ((by fun_prop : Continuous fun w : Vel 3 ↦ (1 + ‖w - 0‖) ^ k * (‖w - 0‖ ^ 2 * mu w))
      |>.aestronglyMeasurable) (Filter.Eventually.of_forall fun w ↦ ?_)
  have hW : 0 < 1 + ‖w - 0‖ := by positivity
  have hm : 0 ≤ mu w := (maxwellian_pos one_pos (by norm_num) w).le
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), Real.rpow_add hW, Real.rpow_two]
  have : ‖w - 0‖ ^ 2 ≤ (1 + ‖w - 0‖) ^ 2 := by gcongr; linarith
  have : 0 ≤ (1 + ‖w - 0‖) ^ k := by positivity
  calc (1 + ‖w - 0‖) ^ k * (‖w - 0‖ ^ 2 * mu w)
      ≤ (1 + ‖w - 0‖) ^ k * ((1 + ‖w - 0‖) ^ 2 * mu w) := by gcongr
    _ = _ := by ring

/-- **(5.2b) at the reference Maxwellian.** -/
theorem diffMatrix_mu_comparable (hγ : 0 ≤ γ) : ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∀ x ξ : Vel 3,
    sigmaForm γ 1 0 x ξ / C₀ ≤ ⟪diffMatrix γ mu x ξ, ξ⟫ ∧
      ⟪diffMatrix γ mu x ξ, ξ⟫ ≤ C₀ * sigmaForm γ 1 0 x ξ := by
  obtain ⟨c₁, hc₁, hlow⟩ := exists_inner_diffMatrix_maxwellian_ge (d := 3) (by norm_num) hγ
    one_pos (by norm_num : (0 : ℝ) < 3 / 5) 0
  have hK := abs_inner_diffMatrix_le_aniso (γ := γ) (f := mu) (a := 0) (by linarith)
    (continuous_maxwellian (ρ := 1) (u := (0 : Vel 3)) (θ := 3 / 5)).aestronglyMeasurable
    (integrable_weight_mu _ (by linarith)) (integrable_weight_sq_mu _ (by linarith))
  set K := 16 * ((∫ w, (1 + ‖w - 0‖) ^ (γ + 2) * |mu w|)
    + ∫ w, (1 + ‖w - 0‖) ^ (γ + 2) * (‖w - 0‖ ^ 2 * |mu w|)) with hKdef
  have hK0 : 0 ≤ K := by
    have h1 : 0 ≤ ∫ w : Vel 3, (1 + ‖w - 0‖) ^ (γ + 2) * |mu w| :=
      integral_nonneg fun w ↦ by positivity
    have h2 : 0 ≤ ∫ w : Vel 3, (1 + ‖w - 0‖) ^ (γ + 2) * (‖w - 0‖ ^ 2 * |mu w|) :=
      integral_nonneg fun w ↦ by positivity
    rw [hKdef]; positivity
  set K₂ : ℝ := √2 ^ (γ + 2)
  have hK₂ : 0 ≤ K₂ := by positivity
  refine ⟨max 1 (max c₁⁻¹ (K * K₂)), le_max_left _ _, fun x ξ ↦ ⟨?_, ?_⟩⟩
  · have h1 := sigmaForm_le_gen hγ x ξ
    have h2 : c₁ * Landau.sigmaForm 0 γ x ξ ≤ ⟪diffMatrix γ mu x ξ, ξ⟫ := hlow x ξ
    have hS : 0 ≤ sigmaForm γ 1 0 x ξ := sigmaForm_nonneg_loc 1 zero_le_one 0 x ξ
    have hC : c₁⁻¹ ≤ max 1 (max c₁⁻¹ (K * K₂)) := (le_max_left _ _).trans (le_max_right _ _)
    have hCpos : 0 < max 1 (max c₁⁻¹ (K * K₂)) := lt_of_lt_of_le one_pos (le_max_left _ _)
    rw [div_le_iff₀ hCpos, mul_comm _ (max 1 (max c₁⁻¹ (K * K₂)))]
    calc sigmaForm γ 1 0 x ξ ≤ c₁⁻¹ * (c₁ * Landau.sigmaForm 0 γ x ξ) := by
          rw [← mul_assoc, inv_mul_cancel₀ hc₁.ne', one_mul]; exact h1
      _ ≤ max 1 (max c₁⁻¹ (K * K₂)) * ⟪diffMatrix γ mu x ξ, ξ⟫ := by
          have : 0 ≤ c₁ * Landau.sigmaForm 0 γ x ξ :=
            mul_nonneg hc₁.le (Landau.sigmaForm_nonneg _ _)
          calc c₁⁻¹ * (c₁ * Landau.sigmaForm 0 γ x ξ)
              ≤ max 1 (max c₁⁻¹ (K * K₂)) * (c₁ * Landau.sigmaForm 0 γ x ξ) := by gcongr
            _ ≤ _ := by gcongr
  · have h1 := gen_le_sigmaForm hγ x ξ
    have hS : 0 ≤ sigmaForm γ 1 0 x ξ := sigmaForm_nonneg_loc 1 zero_le_one 0 x ξ
    have h2 : ⟪diffMatrix γ mu x ξ, ξ⟫ ≤ K * Landau.sigmaForm 0 γ x ξ :=
      (le_abs_self _).trans (hK x ξ)
    have hC : K * K₂ ≤ max 1 (max c₁⁻¹ (K * K₂)) := (le_max_right _ _).trans (le_max_right _ _)
    calc ⟪diffMatrix γ mu x ξ, ξ⟫ ≤ K * (K₂ * sigmaForm γ 1 0 x ξ) :=
          h2.trans (mul_le_mul_of_nonneg_left h1 hK0)
      _ = (K * K₂) * sigmaForm γ 1 0 x ξ := by ring
      _ ≤ _ := by gcongr

/-! ### Schwartz functions in the reference variables -/

/-- If `f` is a Schwartz function and `c ≠ 0`, then the map `fun x ↦ f (u + c • x)` is a Schwartz
function. -/
theorem isSchwartzFn_ref {f : Vel 3 → ℝ} (hf : IsSchwartzFn f) {c : ℝ} (hc : c ≠ 0) (u : Vel 3) :
    IsSchwartzFn fun x ↦ f (u + c • x) := by
  have h := isSchwartzFn_comp_smul (isSchwartzFn_comp_add hf u) hc
  simpa [add_comm] using h

/-- If `f` is a Schwartz function, then `fun x ↦ f x ^ 2` is integrable. -/
theorem schwartzFn_integrable_sq {f : Vel 3 → ℝ} (hf : IsSchwartzFn f) :
    Integrable fun x ↦ f x ^ 2 := by
  obtain ⟨φ, rfl⟩ := hf
  exact (memLp_two_iff_integrable_sq φ.continuous.aestronglyMeasurable).1 (φ.memLp 2 two_ne_zero)

/-- `wL2² = ∫ ⟨V̊⟩^{−2N} f²`. -/
theorem wL2_sq {N : ℝ} (c : ℝ) (u : Vel 3) {f : Vel 3 → ℝ} (hf : Continuous f) :
    wL2 N c u f ^ 2 = ∫ V, bracket (ringV c u V) ^ (-(2 * N)) * f V ^ 2 := by
  rw [wL2, Real.sq_sqrt ENNReal.toReal_nonneg, integral_eq_lintegral_of_nonneg_ae]
  · exact Filter.Eventually.of_forall fun V ↦ by have := bracket_pos (ringV c u V); positivity
  · refine Continuous.aestronglyMeasurable ?_
    have : Continuous fun V ↦ ringV c u V := by unfold ringV; fun_prop
    exact ((continuous_bracket.comp this).rpow_const fun V ↦
      Or.inl (bracket_pos _).ne').mul (hf.pow 2)

/-- The weighted `L²` norm in the reference variables is controlled by `wL2`. -/
theorem integral_ref_le_wL2 {c : ℝ} (hc : 0 < c) (u : Vel 3) {f : Vel 3 → ℝ}
    (hf : IsSchwartzFn f) {N : ℝ} (hN : 0 ≤ N) :
    ∫ w, (1 + ‖w - 0‖) ^ (-2 * N) * f (u + c • w) ^ 2 ≤ (c ^ 3)⁻¹ * wL2 N c u f ^ 2 := by
  have hF := isSchwartzFn_ref hf hc.ne' u
  have hFi := schwartzFn_integrable_sq hF
  have hFc := Implosion.IsSchwartzFn.continuous_lb hF
  have hjc : Continuous fun w : Vel 3 ↦ bracket w ^ (-(2 * N)) :=
    continuous_bracket.rpow_const fun w ↦ Or.inl (bracket_pos w).ne'
  have i2 : Integrable fun w ↦ bracket w ^ (-(2 * N)) * f (u + c • w) ^ 2 := by
    refine hFi.mono' (hjc.mul (hFc.pow 2)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun w ↦ ?_)
    have h1 : bracket w ^ (-(2 * N)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (one_le_bracket w) (by linarith)
    have h0 : 0 ≤ bracket w ^ (-(2 * N)) := (Real.rpow_pos_of_pos (bracket_pos w) _).le
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    nlinarith [sq_nonneg (f (u + c • w))]
  have i1 : Integrable fun w : Vel 3 ↦ (1 + ‖w - 0‖) ^ (-2 * N) * f (u + c • w) ^ 2 := by
    refine hFi.mono' (Continuous.aestronglyMeasurable (by
      have : Continuous fun w : Vel 3 ↦ (1 + ‖w - 0‖) ^ (-2 * N) :=
        Continuous.rpow_const (by fun_prop) fun w ↦ Or.inl (by positivity)
      exact this.mul (hFc.pow 2))) (Filter.Eventually.of_forall fun w ↦ ?_)
    have h1 : (1 + ‖w - 0‖) ^ (-2 * N) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg (w - 0)]) (by linarith)
    have h0 : 0 ≤ (1 + ‖w - 0‖) ^ (-2 * N) := by positivity
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    nlinarith [sq_nonneg (f (u + c • w))]
  calc ∫ w, (1 + ‖w - 0‖) ^ (-2 * N) * f (u + c • w) ^ 2
      ≤ ∫ w, bracket w ^ (-(2 * N)) * f (u + c • w) ^ 2 := by
        refine integral_mono i1 i2 fun w ↦ ?_
        have : (1 + ‖w - 0‖) ^ (-2 * N) ≤ bracket w ^ (-(2 * N)) := by
          rw [neg_mul]
          exact Real.rpow_le_rpow_of_nonpos (bracket_pos w) (by
            simpa using bracket_le_one_add w) (by linarith)
        exact mul_le_mul_of_nonneg_right this (sq_nonneg _)
    _ = (c ^ 3)⁻¹ * wL2 N c u f ^ 2 := by
        rw [wL2_sq c u (Implosion.IsSchwartzFn.continuous_lb hf),
            integral_eq_pow_mul_integral_affine u hc
          (fun V ↦ bracket (ringV c u V) ^ (-(2 * N)) * f V ^ 2), smul_eq_mul,
          ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
        simp only [ringV_add_smul hc.ne']

/-- If `0 < c`, then the map `fun x ↦ √(M1loc c u (u + c • x)) * f (u + c • x)` is given
pointwise by `fun x ↦ √((c ^ 3)⁻¹) * (√(mu x) * f (u + c • x))`. -/
theorem sqrt_M1loc_mul_ref {c : ℝ} (hc : 0 < c) (u : Vel 3) (f : Vel 3 → ℝ) :
    (fun x ↦ √(M1loc c u (u + c • x)) * f (u + c • x)) =
      fun x ↦ √((c ^ 3)⁻¹) * (√(mu x) * f (u + c • x)) := by
  funext x; rw [sqrt_M1loc_add_smul hc]; ring

/-- If `0 < c`, then `diffMatrix γ (fun W ↦ √(M1loc c u W) * f W) V e` equals `(c ^ (γ + 5) *
√((c ^ 3)⁻¹)) • diffMatrix γ (fun x ↦ √(mu x) * f (u + c • x)) (ringV c u V) e`. -/
theorem diffMatrix_sqrtM1_eq_ref {c : ℝ} (hc : 0 < c) (u : Vel 3) (f : Vel 3 → ℝ) (V e : Vel 3) :
    diffMatrix γ (fun W ↦ √(M1loc c u W) * f W) V e =
      (c ^ (γ + 5) * √((c ^ 3)⁻¹)) •
        diffMatrix γ (fun x ↦ √(mu x) * f (u + c • x)) (ringV c u V) e := by
  rw [diffMatrix_eq_ref hc u, sqrt_M1loc_mul_ref hc, diffMatrix_const_mul, smul_smul]

/-- If `0 < c`, then `drift γ F V` equals `c ^ (γ + 4) • drift γ (fun x ↦ F (u + c • x)) (ringV c
u V)`. -/
theorem drift_eq_ref {c : ℝ} (hc : 0 < c) (u : Vel 3) (F : Vel 3 → ℝ) (V : Vel 3) :
    drift γ F V = c ^ (γ + 4) • drift γ (fun x ↦ F (u + c • x)) (ringV c u V) := by
  have h1 := drift_comp_smul γ hc (fun y ↦ F (y + u)) (ringV c u V)
  rw [drift_comp_add_right] at h1
  have e1 : (fun x ↦ F (u + c • x)) = fun x ↦ F (c • x + u) := by funext x; rw [add_comm]
  rw [e1, h1, add_comm (c • ringV c u V) u, add_smul_ringV hc.ne', smul_smul, inv_rpow hc.le]
  have h3 : c ^ 3 ≠ 0 := pow_ne_zero _ hc.ne'
  have h4 : c ^ (γ + 1) ≠ 0 := (rpow_pos_of_pos hc _).ne'
  have e : c ^ (γ + 4) * ((c ^ 3)⁻¹ * (c ^ (γ + 1))⁻¹) = 1 := by
    rw [show γ + 4 = (γ + 1) + 3 by ring, ← Implosion.pow_three_mul_rpow hc]; field_simp
  rw [e, one_smul]


/-- The Gaussian moment constant `B_k = ‖⟨w⟩^{k+N} µ^{1/2}‖_{L²}`. -/
def momB (k N : ℝ) : ℝ := √(∫ w : Vel 3, (1 + ‖w - 0‖) ^ (2 * (k + N)) * maxwellian 1 0 (3 / 5) w)

/-- `momB k N` is nonnegative. -/
theorem momB_nonneg (k N : ℝ) : 0 ≤ momB k N := Real.sqrt_nonneg _

/-- `wL2 N c u f` is nonnegative. -/
theorem wL2_nonneg (N c : ℝ) (u : Vel 3) (f : Vel 3 → ℝ) : 0 ≤ wL2 N c u f := Real.sqrt_nonneg _

/-- Weighted `L¹` moments of `µ^{1/2} f(u + c ·)` are controlled by `wL2`. -/
theorem ref_moment_le {c : ℝ} (hc : 0 < c) (u : Vel 3) {f : Vel 3 → ℝ} (hf : IsSchwartzFn f)
    {N : ℝ} (hN : 0 ≤ N) {k : ℝ} (hkN : 0 ≤ k + N) :
    Integrable (fun w ↦ (1 + ‖w - 0‖) ^ k * (√(mu w) * f (u + c • w))) ∧
    ∫ w, (1 + ‖w - 0‖) ^ k * |√(mu w) * f (u + c • w)| ≤
      momB k N * √((c ^ 3)⁻¹) * wL2 N c u f := by
  have hF := isSchwartzFn_ref hf hc.ne' u
  have hFc := Implosion.IsSchwartzFn.continuous_lb hF
  have hfi : Integrable fun w : Vel 3 ↦ (1 + ‖w - 0‖) ^ (-2 * N) * f (u + c • w) ^ 2 := by
    refine (schwartzFn_integrable_sq hF).mono' (Continuous.aestronglyMeasurable (by
      have : Continuous fun w : Vel 3 ↦ (1 + ‖w - 0‖) ^ (-2 * N) :=
        Continuous.rpow_const (by fun_prop) fun w ↦ Or.inl (by positivity)
      exact this.mul (hFc.pow 2))) (Filter.Eventually.of_forall fun w ↦ ?_)
    have h1 : (1 + ‖w - 0‖) ^ (-2 * N) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg (w - 0)]) (by linarith)
    have h0 : 0 ≤ (1 + ‖w - 0‖) ^ (-2 * N) := by positivity
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    nlinarith [sq_nonneg (f (u + c • w))]
  obtain ⟨hi, hle⟩ := integral_weight_mul_abs_sqrt_maxwellian_mul_le (θ := 3 / 5) (k := k)
    (by norm_num) hkN (a := (0 : Vel 3)) hFc.aestronglyMeasurable hfi
  refine ⟨hi, hle.trans ?_⟩
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (momB_nonneg k N)
  calc √(∫ w, (1 + ‖w - 0‖) ^ (-2 * N) * f (u + c • w) ^ 2)
      ≤ √((c ^ 3)⁻¹ * wL2 N c u f ^ 2) := Real.sqrt_le_sqrt (integral_ref_le_wL2 hc u hf hN)
    _ = √((c ^ 3)⁻¹) * wL2 N c u f := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (wL2_nonneg N c u f)]

/-- If `0 < c`, then `√((c ^ 3)⁻¹) * √((c ^ 3)⁻¹)` equals `c⁻¹ ^ 3`. -/
theorem sqrt_inv_pow_three_sq {c : ℝ} (hc : 0 < c) : √((c ^ 3)⁻¹) * √((c ^ 3)⁻¹) = c⁻¹ ^ 3 := by
  rw [Real.mul_self_sqrt (by positivity), inv_pow]

/-- If `0 ≤ x`, then `(1 + ‖w - 0‖) ^ k * (‖w - 0‖ ^ 2 * x)` is bounded above by `(1 + ‖w - 0‖) ^
(k + 2) * x`. -/
theorem weight_sq_le (k : ℝ) (w : Vel 3) {x : ℝ} (hx : 0 ≤ x) :
    (1 + ‖w - 0‖) ^ k * (‖w - 0‖ ^ 2 * x) ≤ (1 + ‖w - 0‖) ^ (k + 2) * x := by
  have hW : 0 < 1 + ‖w - 0‖ := by positivity
  rw [Real.rpow_add hW, Real.rpow_two]
  have : ‖w - 0‖ ^ 2 ≤ (1 + ‖w - 0‖) ^ 2 := by gcongr; linarith
  have : 0 ≤ (1 + ‖w - 0‖) ^ k := by positivity
  calc (1 + ‖w - 0‖) ^ k * (‖w - 0‖ ^ 2 * x)
      ≤ (1 + ‖w - 0‖) ^ k * ((1 + ‖w - 0‖) ^ 2 * x) := by gcongr
    _ = _ := by ring

/-- If `0 < c`, then `c ^ (a + 3) * (c ^ 3)⁻¹` equals `c ^ a`. -/
theorem rpow_add_five_mul_inv {c : ℝ} (hc : 0 < c) (a : ℝ) : c ^ (a + 3) * (c ^ 3)⁻¹ = c ^ a := by
  rw [← Implosion.pow_three_mul_rpow hc a]; field_simp

/-- If `0 ≤ p`, then `(1 + ‖x - 0‖) ^ p` is bounded above by `√2 ^ p * bracket x ^ p`. -/
theorem one_add_norm_rpow_le {p : ℝ} (hp : 0 ≤ p) (x : Vel 3) :
    (1 + ‖x - 0‖) ^ p ≤ √2 ^ p * bracket x ^ p := by
  rw [sub_zero, ← Real.mul_rpow (by positivity) (bracket_pos x).le]
  exact Real.rpow_le_rpow (by positivity) (one_add_norm_le_bracket x) hp

/-- The Fréchet derivative of `ringV c u` at `V` is `c⁻¹ • ContinuousLinearMap.id ℝ (Vel 3)`. -/
theorem hasFDerivAt_ringV (c : ℝ) (u V : Vel 3) :
    HasFDerivAt (ringV c u) (c⁻¹ • ContinuousLinearMap.id ℝ (Vel 3)) V :=
  ((hasFDerivAt_id V).sub_const u).const_smul c⁻¹

/-- **(5.3)**, cases `i = 0, 1`. -/
theorem deriv_diffMatrix_sqrtM1_le_01 (hγ : 0 ≤ γ) (N : ℝ) (hN : 0 ≤ N) (i : ℕ) (hi : i ≤ 1) :
    ∃ C : ℝ, ∀ c, 0 < c → ∀ (u : Vel 3) (f : Vel 3 → ℝ), IsSchwartzFn f → ∀ V w : Vel 3,
      ‖w‖ ≤ 1 →
      ‖iteratedFDeriv ℝ i (fun V' ↦ diffMatrix γ (fun W ↦ √(M1loc c u W) * f W) V' w) V‖ ≤
        C * wL2 N c u f * c ^ (γ + 2 - i) * bracket (ringV c u V) ^ (γ + 2 - i) := by
  interval_cases i
  · refine ⟨2 * momB (γ + 2) N * √2 ^ (γ + 2), fun c hc u f hf V w hw ↦ ?_⟩
    simp only [CharP.cast_eq_zero, sub_zero]
    obtain ⟨hi2, hm2⟩ := ref_moment_le hc u hf hN (k := γ + 2) (by linarith)
    have hb := norm_diffMatrix_le (γ := γ) (a := 0) (by linarith) hi2 (ringV c u V) w
    have hcp : 0 ≤ c ^ (γ + 5) * √((c ^ 3)⁻¹) := by positivity
    rw [norm_iteratedFDeriv_zero, diffMatrix_sqrtM1_eq_ref hc u f V w, norm_smul,
      Real.norm_eq_abs, abs_of_nonneg hcp]
    have hJ := one_add_norm_rpow_le (by linarith : 0 ≤ γ + 2) (ringV c u V)
    have hw0 := norm_nonneg w
    have hB := momB_nonneg (γ + 2) N
    have hL := wL2_nonneg N c u f
    have hj : 0 ≤ bracket (ringV c u V) ^ (γ + 2) := (Real.rpow_pos_of_pos (bracket_pos _) _).le
    calc c ^ (γ + 5) * √((c ^ 3)⁻¹) *
          ‖diffMatrix γ (fun x ↦ √(mu x) * f (u + c • x)) (ringV c u V) w‖
        ≤ c ^ (γ + 5) * √((c ^ 3)⁻¹) * (2 * (√2 ^ (γ + 2) * bracket (ringV c u V) ^ (γ + 2)) * 1 *
            (momB (γ + 2) N * √((c ^ 3)⁻¹) * wL2 N c u f)) := by
          refine mul_le_mul_of_nonneg_left (hb.trans ?_) hcp
          exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hJ (by norm_num)) hw
            (norm_nonneg _) (by positivity)) hm2 (integral_nonneg fun _ ↦ by positivity)
            (by positivity)
      _ = 2 * momB (γ + 2) N * √2 ^ (γ + 2) * wL2 N c u f *
            (c ^ (γ + 5) * (√((c ^ 3)⁻¹) * √((c ^ 3)⁻¹))) * bracket (ringV c u V) ^ (γ + 2) := by
          ring
      _ = _ := by
          rw [sqrt_inv_pow_three_sq hc, show γ + 5 = (γ + 2) + 3 by ring, inv_pow,
            rpow_add_five_mul_inv hc]
  · refine ⟨(|γ + 2| + |γ| + 2) * momB (γ + 1) N * √2 ^ (γ + 1),
      fun c hc u f hf V w hw ↦ ?_⟩
    rw [show γ + 2 - ((1 : ℕ) : ℝ) = γ + 1 by push_cast; ring]
    obtain ⟨hi1, hm1⟩ := ref_moment_le hc u hf hN (k := γ + 1) (by linarith)
    obtain ⟨hi2, -⟩ := ref_moment_le hc u hf hN (k := γ + 2) (by linarith)
    set G : Vel 3 → ℝ := fun x ↦ √(mu x) * f (u + c • x) with hG
    have hF := isSchwartzFn_ref hf hc.ne' u
    have hGc : Continuous G := (continuous_maxwellian.sqrt).mul
        (Implosion.IsSchwartzFn.continuous_lb hF)
    have hi2' : Integrable fun x : Vel 3 ↦ (1 + ‖x‖) ^ (γ + 2) * G x := by
      simpa only [sub_zero] using hi2
    obtain ⟨hdiff, hb⟩ := norm_fderiv_diffMatrix_le (γ := γ) (a := 0) (by linarith)
      hGc.aestronglyMeasurable hi2' hi1 (ringV c u V) w
    set s : ℝ := c ^ (γ + 5) * √((c ^ 3)⁻¹) with hs
    have hcp : 0 ≤ s := by positivity
    have hfun : (fun V' ↦ diffMatrix γ (fun W ↦ √(M1loc c u W) * f W) V' w) =
        fun V' ↦ s • (fun y ↦ diffMatrix γ G y w) (ringV c u V') :=
      funext fun V' ↦ diffMatrix_sqrtM1_eq_ref hc u f V' w
    have hD : HasFDerivAt (fun V' ↦ s • (fun y ↦ diffMatrix γ G y w) (ringV c u V'))
        (s • (fderiv ℝ (fun y ↦ diffMatrix γ G y w) (ringV c u V)).comp
          (c⁻¹ • ContinuousLinearMap.id ℝ (Vel 3))) V :=
      (hdiff.hasFDerivAt.comp V (hasFDerivAt_ringV c u V)).const_smul s
    rw [hfun, norm_iteratedFDeriv_one, hD.fderiv, norm_smul,
      Real.norm_eq_abs, abs_of_nonneg hcp]
    have hcomp : ‖(fderiv ℝ (fun y ↦ diffMatrix γ G y w) (ringV c u V)).comp
        (c⁻¹ • ContinuousLinearMap.id ℝ (Vel 3))‖ ≤
        ‖fderiv ℝ (fun y ↦ diffMatrix γ G y w) (ringV c u V)‖ * c⁻¹ := by
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
      gcongr
      refine (norm_smul_le c⁻¹ (ContinuousLinearMap.id ℝ (Vel 3))).trans ?_
      rw [Real.norm_eq_abs, abs_of_pos (inv_pos.2 hc)]
      exact mul_le_of_le_one_right (inv_pos.2 hc).le ContinuousLinearMap.norm_id_le
    have hJ := one_add_norm_rpow_le (by linarith : 0 ≤ γ + 1) (ringV c u V)
    have hB := momB_nonneg (γ + 1) N
    have hL := wL2_nonneg N c u f
    have hK : 0 ≤ |γ + 2| + |γ| + 2 := by positivity
    have hm1' : ∫ x, (1 + ‖x - 0‖) ^ (γ + 1) * |G x| ≤
        momB (γ + 1) N * √((c ^ 3)⁻¹) * wL2 N c u f := hm1
    calc s * ‖(fderiv ℝ (fun y ↦ diffMatrix γ G y w) (ringV c u V)).comp
          (c⁻¹ • ContinuousLinearMap.id ℝ (Vel 3))‖
        ≤ s * (((|γ + 2| + |γ| + 2) * (√2 ^ (γ + 1) * bracket (ringV c u V) ^ (γ + 1)) * 1 *
            (momB (γ + 1) N * √((c ^ 3)⁻¹) * wL2 N c u f)) * c⁻¹) := by
          refine mul_le_mul_of_nonneg_left (hcomp.trans ?_) hcp
          refine mul_le_mul_of_nonneg_right (hb.trans ?_) (inv_pos.2 hc).le
          have hj : 0 ≤ bracket (ringV c u V) ^ (γ + 1) :=
              (Real.rpow_pos_of_pos (bracket_pos _) _).le
          have h0 : 0 ≤ (|γ + 2| + |γ| + 2) * (√2 ^ (γ + 1) * bracket (ringV c u V) ^ (γ + 1)) :=
            mul_nonneg hK (mul_nonneg (by positivity) hj)
          exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hJ hK) hw
            (norm_nonneg _) h0) hm1' (integral_nonneg fun _ ↦ by positivity)
            (by simpa using h0)
      _ = (|γ + 2| + |γ| + 2) * momB (γ + 1) N * √2 ^ (γ + 1) * wL2 N c u f *
            ((c ^ (γ + 2 + 3) * (√((c ^ 3)⁻¹) * √((c ^ 3)⁻¹))) * c⁻¹) *
            bracket (ringV c u V) ^ (γ + 1) := by
          rw [hs, show γ + 2 + 3 = γ + 5 by ring]; ring
      _ = _ := by
          rw [sqrt_inv_pow_three_sq hc, inv_pow, rpow_add_five_mul_inv hc,
            ← Real.rpow_neg_one, ← Real.rpow_add hc]
          ring_nf

/-! ### Decay of Schwartz functions (auxiliary) -/

section Decay

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Schwartz functions decay faster than any power: `‖φ x‖ ≤ C (1 + |x|)^{−p}`. -/
theorem schwartz_decay (φ : 𝓢(Vel 3, E)) (p : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ x, ‖φ x‖ ≤ C * (1 + ‖x‖) ^ (-p) := by
  set k : ℕ := ⌈p⌉₊
  refine ⟨2 ^ k * (Finset.Iic (k, 0)).sup (fun m ↦ SchwartzMap.seminorm ℝ m.1 m.2) φ,
    by positivity, fun x ↦ ?_⟩
  have h := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (k, 0)) (k := k) (n := 0)
    le_rfl le_rfl φ x
  rw [norm_iteratedFDeriv_zero] at h
  have hx : (1 : ℝ) ≤ 1 + ‖x‖ := by linarith [norm_nonneg x]
  have hx0 : 0 < 1 + ‖x‖ := by linarith
  have hp : (1 + ‖x‖) ^ p ≤ (1 + ‖x‖) ^ k := by
    rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le hx (Nat.le_ceil p)
  have hpos : 0 < (1 + ‖x‖) ^ p := Real.rpow_pos_of_pos hx0 p
  rw [Real.rpow_neg hx0.le, ← div_eq_mul_inv, le_div_iff₀ hpos]
  calc ‖φ x‖ * (1 + ‖x‖) ^ p ≤ ‖φ x‖ * (1 + ‖x‖) ^ k :=
        mul_le_mul_of_nonneg_left hp (norm_nonneg _)
    _ = (1 + ‖x‖) ^ k * ‖φ x‖ := mul_comm _ _
    _ ≤ _ := h

omit [NormedSpace ℝ E] in
/-- Functions bounded by `C (1 + |x|)^{−4}` are integrable on `ℝ³`. -/
theorem integrable_of_decay {F : Vel 3 → E} (hF : AEStronglyMeasurable F) {C : ℝ}
    (h : ∀ x, ‖F x‖ ≤ C * (1 + ‖x‖) ^ (-(4 : ℝ))) : Integrable F := by
  have hi : Integrable fun x : Vel 3 ↦ (1 + ‖x‖) ^ (-(4 : ℝ)) :=
    integrable_one_add_norm (by simp; norm_num)
  exact (hi.const_mul C).mono' hF (Filter.Eventually.of_forall h)

end Decay

/-- If `f` is a Schwartz function, then there exists `C` such that `C` is nonnegative and for
every `x`, the absolute value of `f x` is bounded above by `C * (1 + ‖x‖) ^ (-p)`. -/
theorem schwartzFn_decay {f : Vel 3 → ℝ} (hf : IsSchwartzFn f) (p : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ x, |f x| ≤ C * (1 + ‖x‖) ^ (-p) := by
  obtain ⟨φ, rfl⟩ := hf
  simpa [Real.norm_eq_abs] using schwartz_decay φ p

/-- The norm of `gradient f x` equals the norm of `fderiv ℝ f x`. -/
theorem norm_gradient_eq (f : Vel 3 → ℝ) (x : Vel 3) : ‖gradient f x‖ = ‖fderiv ℝ f x‖ := by
  simp [gradient]

/-- If `f` is a Schwartz function, then there exists `C` such that `C` is nonnegative and for
every `x`, the norm of `gradient f x` is bounded above by `C * (1 + ‖x‖) ^ (-p)`. -/
theorem schwartzFn_decay_gradient {f : Vel 3 → ℝ} (hf : IsSchwartzFn f) (p : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ x, ‖gradient f x‖ ≤ C * (1 + ‖x‖) ^ (-p) := by
  obtain ⟨φ, rfl⟩ := hf
  obtain ⟨C, hC, h⟩ := schwartz_decay (SchwartzMap.fderivCLM ℝ (Vel 3) ℝ φ) p
  exact ⟨C, hC, fun x ↦ by rw [norm_gradient_eq]; simpa using h x⟩

/-- If `f` is a Schwartz function, then `f` is of differentiability order `n`. -/
theorem schwartzFn_contDiff {f : Vel 3 → ℝ} (hf : IsSchwartzFn f) {n : ℕ∞} :
    ContDiff ℝ n f := by
  obtain ⟨φ, rfl⟩ := hf
  exact φ.smooth n

/-- `(1 + |x|)^a (1 + |x|)^{−(a + 4)} = (1 + |x|)^{−4}`. -/
theorem weight_mul_decay (a : ℝ) (x : Vel 3) :
    (1 + ‖x‖) ^ a * (1 + ‖x‖) ^ (-(a + 4)) = (1 + ‖x‖) ^ (-(4 : ℝ)) := by
  rw [← Real.rpow_add (by positivity)]; ring_nf

/-! ### Integration by parts without compact support -/

/-- The standard orthonormal coordinate basis of velocity space. -/
local notation "𝔟" => EuclideanSpace.basisFun (Fin 3) ℝ

/-- The absolute value of `fderiv ℝ φ x (𝔟 j)` is bounded above by the norm of `fderiv ℝ φ x`. -/
theorem abs_fderiv_apply_basis_le (φ : Vel 3 → ℝ) (x : Vel 3) (j : Fin 3) :
    |fderiv ℝ φ x (𝔟 j)| ≤ ‖fderiv ℝ φ x‖ := by
  have h := (fderiv ℝ φ x).le_opNorm (𝔟 j)
  rw [(𝔟).orthonormal.1 j, mul_one] at h
  simpa [Real.norm_eq_abs] using h

/-- The absolute value of `⟪𝔟 j, y⟫` is bounded above by the norm of `y`. -/
theorem abs_inner_basis_le (j : Fin 3) (y : Vel 3) : |⟪𝔟 j, y⟫| ≤ ‖y‖ := by
  refine (abs_real_inner_le_norm _ _).trans ?_
  rw [(𝔟).orthonormal.1 j, one_mul]

/-- **Integration by parts** `∫ (∇ · F) φ = −∫ ⟪F, ∇φ⟫` for `C¹` fields under integrability
assumptions (no compact support). -/
theorem integral_divergence_mul_of_integrable {F : Vel 3 → Vel 3} {φ : Vel 3 → ℝ}
    (hF : ContDiff ℝ 1 F) (hφ : ContDiff ℝ 1 φ)
    (h1 : Integrable fun x ↦ ‖fderiv ℝ F x‖ * |φ x|)
    (h2 : Integrable fun x ↦ ‖F x‖ * ‖fderiv ℝ φ x‖)
    (h3 : Integrable fun x ↦ ‖F x‖ * |φ x|) :
    ∫ x, divergence F x * φ x = -∫ x, ⟪F x, gradient φ x⟫ := by
  have hFd : Differentiable ℝ F := hF.differentiable one_ne_zero
  have hφd : Differentiable ℝ φ := hφ.differentiable one_ne_zero
  set Fj : Fin 3 → Vel 3 → ℝ := fun j x ↦ ⟪𝔟 j, F x⟫ with hFj
  have hFjC : ∀ j, ContDiff ℝ 1 (Fj j) := fun j ↦ contDiff_const.inner ℝ hF
  have hDFj : ∀ j x, fderiv ℝ (Fj j) x = (innerSL ℝ (𝔟 j)).comp (fderiv ℝ F x) := fun j x ↦
    ((innerSL ℝ (𝔟 j)).hasFDerivAt.comp x (hFd x).hasFDerivAt).fderiv
  have hDj : ∀ j, Continuous fun x ↦ fderiv ℝ (Fj j) x (𝔟 j) := fun j ↦
    ((hFjC j).continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hdφ : ∀ j, Continuous fun x ↦ fderiv ℝ φ x (𝔟 j) := fun j ↦
    (hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hl : ∀ v, divergence F v * φ v = ∑ j, φ v * fderiv ℝ (Fj j) v (𝔟 j) := by
    intro v
    rw [divergence_eq_sum (hFd v), Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  have hr : ∀ v, ⟪F v, gradient φ v⟫ = ∑ j, fderiv ℝ φ v (𝔟 j) * Fj j v := by
    intro v
    rw [← (𝔟).sum_inner_mul_inner (F v) (gradient φ v)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [real_inner_comm (gradient φ v) (𝔟 j), inner_gradient_left, hFj]
    simp only [real_inner_comm (𝔟 j) (F v)]
    ring
  have i1 : ∀ j, Integrable fun x ↦ fderiv ℝ φ x (𝔟 j) * Fj j x := fun j ↦
    (h2.mono' ((hdφ j).mul (hFjC j).continuous).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul, mul_comm]
        exact mul_le_mul (abs_inner_basis_le j _) (abs_fderiv_apply_basis_le φ x j)
          (abs_nonneg _) (norm_nonneg _)))
  have i2 : ∀ j, Integrable fun x ↦ φ x * fderiv ℝ (Fj j) x (𝔟 j) := fun j ↦
    (h1.mono' (hφ.continuous.mul (hDj j)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul, mul_comm, hDFj]
        refine mul_le_mul ?_ le_rfl (abs_nonneg _) (norm_nonneg _)
        simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply]
        exact (abs_inner_basis_le j _).trans
          (by simpa using (fderiv ℝ F x).le_opNorm (𝔟 j))))
  have i3 : ∀ j, Integrable fun x ↦ φ x * Fj j x := fun j ↦
    (h3.mono' (hφ.continuous.mul (hFjC j).continuous).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right (abs_inner_basis_le j _) (abs_nonneg _)))
  simp_rw [hl, hr]
  rw [integral_finsetSum _ fun j _ ↦ i2 j, integral_finsetSum _ fun j _ ↦ i1 j,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (i1 j) (i2 j) (i3 j)
    (fun x _ ↦ hφd x) (fun x _ ↦ ((hFjC j).differentiable one_ne_zero x))

/-- Weighted squares of rapidly decaying continuous functions are integrable. -/
theorem integrable_weight_mul_sq_of_decay {F : Vel 3 → ℝ} (hF : Continuous F) (a : ℝ)
    (hdec : ∀ p : ℝ, ∃ C, 0 ≤ C ∧ ∀ x, |F x| ≤ C * (1 + ‖x‖) ^ (-p)) :
    Integrable fun x ↦ (1 + ‖x - 0‖) ^ a * F x ^ 2 := by
  obtain ⟨C₁, hC₁, h₁⟩ := hdec (a + 4)
  obtain ⟨C₀, hC₀, h₀⟩ := hdec 0
  refine integrable_of_decay (C := C₁ * C₀) (Continuous.aestronglyMeasurable (by
    have : Continuous fun x : Vel 3 ↦ (1 + ‖x - 0‖) ^ a :=
      Continuous.rpow_const (by fun_prop) fun x ↦ Or.inl (by positivity)
    exact this.mul (hF.pow 2))) fun x ↦ ?_
  have hW : 0 < 1 + ‖x‖ := by positivity
  have e1 := h₁ x
  have e0 := h₀ x
  rw [neg_zero, Real.rpow_zero, mul_one] at e0
  rw [sub_zero, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hW _), abs_pow,
    sq, ← weight_mul_decay a x]
  have : 0 ≤ (1 + ‖x‖) ^ a := by positivity
  calc (1 + ‖x‖) ^ a * (|F x| * |F x|)
      ≤ (1 + ‖x‖) ^ a * ((C₁ * (1 + ‖x‖) ^ (-(a + 4))) * C₀) := by
        gcongr
    _ = _ := by ring

/-- If `f` is a Schwartz function, then for every `p : ℝ`, there exists `C` such that `C` is
nonnegative and for every `x`, the absolute value of `‖gradient f x‖` is bounded above by `C * (1
+ ‖x‖) ^ (-p)`. -/
theorem schwartzFn_decay_norm_gradient {f : Vel 3 → ℝ} (hf : IsSchwartzFn f) :
    ∀ p : ℝ, ∃ C, 0 ≤ C ∧ ∀ x, |‖gradient f x‖| ≤ C * (1 + ‖x‖) ^ (-p) := fun p ↦ by
  simpa using schwartzFn_decay_gradient hf p

/-- If `f` is a Schwartz function, then the gradient of `f` is continuous. -/
theorem schwartzFn_continuous_gradient {f : Vel 3 → ℝ} (hf : IsSchwartzFn f) :
    Continuous (gradient f) :=
  continuous_gradient (schwartzFn_contDiff hf (n := 1))

/-- **Hardy-type inequality** for Schwartz functions: `3 ∫ g² ≤ ∫ (|v|² g² + |∇g|²)`
(`Landau.mul_integral_sq_le_integral_norm_sq_mul_sq_add_schwartz` of `Conservation.lean`). -/
theorem three_mul_integral_sq_le_integral_norm_sub_sq_mul_sq_add {g : Vel 3 → ℝ}
    (hg : IsSchwartzFn g) :
    3 * ∫ v, g v ^ 2 ≤ ∫ v, (‖v - 0‖ ^ 2 * g v ^ 2 + ‖gradient g v‖ ^ 2) := by
  obtain ⟨φ, rfl⟩ := hg
  simpa using Landau.mul_integral_sq_le_integral_norm_sq_mul_sq_add_schwartz φ

/-- `κ₂ v = (2 · 3/5)⁻¹ v` (`= −∇ log µ^{1/2}`). -/
def kv (v : Vel 3) : Vel 3 := (2 * (3 / 5 : ℝ))⁻¹ • (v - 0)

/-- Integrability of the reference dissipation density of `g` (step in the proof of
`exists_sigmaRef_equiv`). -/
private theorem exists_sigmaRef_equiv_hsI {γ : ℝ} (hγ : 0 ≤ γ)
    (hMm : Measurable (maxwellian (d := 3) 1 (0 : Vel 3) (3 / 5 : ℝ))) {K : ℝ} (hK0 : 0 ≤ K)
    (hK' : ∀ v ξ, |⟪diffMatrix γ mu v ξ, ξ⟫| ≤ K * Landau.sigmaForm (0 : Vel 3) γ v ξ) {q : ℝ}
    (hq : 0 < q) {g : Vel 3 → ℝ} (hgr : Continuous (gradient g)) (hgc' : Continuous g)
    (iP : Integrable (fun x ↦ (1 + ‖x - 0‖) ^ (γ + 2) * g x ^ 2) volume)
    (iD : Integrable (fun x ↦ (1 + ‖x - 0‖) ^ (γ + 2) * ‖gradient g x‖ ^ 2) volume)
    (hrad : ∀ v, Landau.sigmaForm (0 : Vel 3) γ v (kv v) = (1 + ‖v - 0‖) ^ γ * (q * ‖v - 0‖ ^ 2))
    (hMi : Integrable fun w ↦ (1 + ‖w‖) ^ (γ + 2) * mu w)
    (hSle : ∀ v, Landau.sigmaForm (0 : Vel 3) γ v (gradient g v) ≤ (1 + ‖v - 0‖) ^ (γ + 2) *
    ‖gradient g v‖ ^ 2) : Integrable fun v ↦ (⟪diffMatrix γ mu v (gradient g v), gradient g v⟫ +
    ⟪diffMatrix γ mu v (kv v), kv v⟫ * g v ^ 2) := by
  have c1 := continuous_diffMatrix_apply (by linarith) hMm.aestronglyMeasurable hMi hgr
  have c2 := continuous_diffMatrix_apply (by linarith) hMm.aestronglyMeasurable hMi
    (X := fun v ↦ kv v) (by unfold kv; fun_prop)
  refine ((iD.const_mul K).add (iP.const_mul (K * q))).mono'
    ((c1.inner hgr).add ((c2.inner (by unfold kv; fun_prop)).mul (hgc'.pow 2))
      ).aestronglyMeasurable
    (Filter.Eventually.of_forall fun v ↦ ?_)
  simp only [Pi.add_apply]
  have e1 := hK' v (gradient g v)
  have e2 := hK' v (kv v)
  rw [hrad] at e2
  have hw := Landau.weight_mul_sq_le γ (0 : Vel 3) v
  have hS := hSle v
  have hg2 : 0 ≤ g v ^ 2 := sq_nonneg _
  rw [Real.norm_eq_abs]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_nonneg hg2]
  have e3 : |⟪diffMatrix γ mu v (kv v), kv v⟫| *
      g v ^ 2 ≤ K * q * ((1 + ‖v - 0‖) ^ (γ + 2) * g v ^ 2) := by
    calc _ ≤ K * ((1 + ‖v - 0‖) ^ γ * (q * ‖v - 0‖ ^ 2)) * g v ^ 2 :=
          mul_le_mul_of_nonneg_right e2 hg2
      _ = K * q * ((1 + ‖v - 0‖) ^ γ * ‖v - 0‖ ^ 2) * g v ^ 2 := by ring
      _ ≤ K * q * (1 + ‖v - 0‖) ^ (γ + 2) * g v ^ 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw (mul_nonneg hK0 hq.le)) hg2
      _ = _ := by ring
  have e4 : |⟪diffMatrix γ mu v (gradient g v), gradient g v⟫| ≤
      K * ((1 + ‖v - 0‖) ^ (γ + 2) * ‖gradient g v‖ ^ 2) :=
    e1.trans (mul_le_mul_of_nonneg_left hS hK0)
  linarith

/-- **Corollary 5.3 at the reference Gaussian, on Schwartz functions** (the generic
`exists_sigmaNormSq_equiv` is stated on `C²_c`; the proof is the same, with the Hardy inequality
`mul_integral_sq_le_integral_norm_sq_mul_sq_add_schwartz`). -/
theorem exists_sigmaRef_equiv (hγ : 0 ≤ γ) :
    ∃ C > 0, ∀ g : Vel 3 → ℝ, IsSchwartzFn g →
      (∫ v, (1 + ‖v - 0‖) ^ (γ + 2) * g v ^ 2) + ∫ v, Landau.sigmaForm 0 γ v (gradient g v) ≤
          C * sigmaNormSq γ 1 0 (3 / 5) g ∧
        sigmaNormSq γ 1 0 (3 / 5) g ≤
          C * ((∫ v, (1 + ‖v - 0‖) ^ (γ + 2) * g v ^ 2) +
            ∫ v, Landau.sigmaForm 0 γ v (gradient g v)) := by
  have hθ : (0 : ℝ) < 3 / 5 := by norm_num
  obtain ⟨c, hc, hlow⟩ := exists_inner_diffMatrix_maxwellian_ge (d := 3) (by norm_num) hγ one_pos
    hθ (0 : Vel 3)
  have hlow' : ∀ v ξ, c * Landau.sigmaForm (0 : Vel 3) γ v ξ ≤
      ⟪diffMatrix γ mu v ξ, ξ⟫ := hlow
  have hMc : Continuous (maxwellian (d := 3) 1 (0 : Vel 3) (3 / 5 : ℝ)) := continuous_maxwellian
  have hMm : Measurable (maxwellian (d := 3) 1 (0 : Vel 3) (3 / 5 : ℝ)) := hMc.measurable
  have hK := abs_inner_diffMatrix_le_aniso (γ := γ) (f := mu) (a := (0 : Vel 3))
    (by linarith) hMm.aestronglyMeasurable (integrable_weight_mu _ (by linarith))
    (integrable_weight_sq_mu _ (by linarith))
  set K := 16 * ((∫ w, (1 + ‖w - 0‖) ^ (γ + 2) * |mu w|)
    + ∫ w, (1 + ‖w - 0‖) ^ (γ + 2) * (‖w - 0‖ ^ 2 * |mu w|)) with hKdef
  have hK0 : 0 ≤ K := by
    have h1 : 0 ≤ ∫ w, (1 + ‖w - 0‖) ^ (γ + 2) * |mu w| :=
      integral_nonneg fun w ↦ by positivity
    have h2 : 0 ≤ ∫ w, (1 + ‖w - 0‖) ^ (γ + 2) * (‖w - 0‖ ^ 2 * |mu w|) :=
      integral_nonneg fun w ↦ by positivity
    rw [hKdef]; positivity
  have hK' : ∀ v ξ, |⟪diffMatrix γ mu v ξ, ξ⟫| ≤ K * Landau.sigmaForm (0 : Vel 3) γ v ξ :=
    hK
  have hup : ∀ v ξ, ⟪diffMatrix γ mu v ξ, ξ⟫ ≤ K * Landau.sigmaForm (0 : Vel 3) γ v ξ :=
    fun v ξ ↦ (le_abs_self _).trans (hK' v ξ)
  set q : ℝ := (2 * (3 / 5 : ℝ))⁻¹ ^ 2 with hqdef
  have hq : 0 < q := by positivity
  set c' : ℝ := c * q / (1 + q) with hc'def
  have hc' : 0 < c' := by positivity
  have hc'1 : c' ≤ c := by
    rw [hc'def, div_le_iff₀ (by positivity)]; nlinarith
  have hc'2 : c' ≤ c * q := by
    rw [hc'def, div_le_iff₀ (by positivity)]; nlinarith [mul_pos hc hq]
  set C : ℝ := (4 + 2 ^ (γ + 1)) / c' + K * (1 + q) with hCdef
  have hC1 : 0 < (4 + 2 ^ (γ + 1)) / c' := by positivity
  refine ⟨C, by positivity, fun g hg ↦ ?_⟩
  have hg1 : ContDiff ℝ 1 g := schwartzFn_contDiff hg
  have hgr := schwartzFn_continuous_gradient hg
  have hgc' := hg1.continuous
  have hW0 : Continuous fun v : Vel 3 ↦ (1 + ‖v - 0‖) ^ γ :=
    Continuous.rpow_const (f := fun v : Vel 3 ↦ 1 + ‖v - 0‖) (by fun_prop)
      fun v ↦ Or.inl (by positivity)
  have hW2 : Continuous fun v : Vel 3 ↦ (1 + ‖v - 0‖) ^ (γ + 2) :=
    Continuous.rpow_const (f := fun v : Vel 3 ↦ 1 + ‖v - 0‖) (by fun_prop)
      fun v ↦ Or.inl (by positivity)
  -- integrability
  have iP := integrable_weight_mul_sq_of_decay hgc' (γ + 2) (schwartzFn_decay hg)
  have iP2 := integrable_weight_mul_sq_of_decay hgc' 2 (schwartzFn_decay hg)
  have iG := integrable_weight_mul_sq_of_decay hgc' 0 (schwartzFn_decay hg)
  have iD := integrable_weight_mul_sq_of_decay hgr.norm (γ + 2)
    (schwartzFn_decay_norm_gradient hg)
  have iD0 := integrable_weight_mul_sq_of_decay hgr.norm 0 (schwartzFn_decay_norm_gradient hg)
  simp only [Real.rpow_zero, one_mul] at iG iD0
  have hrad : ∀ v, Landau.sigmaForm (0 : Vel 3) γ v (kv v) =
      (1 + ‖v - 0‖) ^ γ * (q * ‖v - 0‖ ^ 2) := fun v ↦ by rw [kv, sigmaForm_radial]
  have hsig : sigmaNormSq γ 1 (0 : Vel 3) (3 / 5 : ℝ) g = ∫ v,
      (⟪diffMatrix γ mu v (gradient g v), gradient g v⟫ +
        ⟪diffMatrix γ mu v (kv v), kv v⟫ *
          g v ^ 2) := rfl
  have hMi : Integrable fun w ↦ (1 + ‖w‖) ^ (γ + 2) * mu w :=
    integrable_weight_mul_maxwellian hθ (by linarith)
  have hSle : ∀ v, Landau.sigmaForm (0 : Vel 3) γ v (gradient g v) ≤
      (1 + ‖v - 0‖) ^ (γ + 2) * ‖gradient g v‖ ^ 2 := fun v ↦ Landau.sigmaForm_le v _
  have hsI : Integrable fun v ↦ (⟪diffMatrix γ mu v (gradient g v), gradient g v⟫ + ⟪diffMatrix γ mu
      v (kv v), kv v⟫ * g v ^ 2) := exists_sigmaRef_equiv_hsI hγ hMm hK0 hK' hq hgr hgc' iP iD hrad
      hMi hSle
  have hSm : Measurable fun v ↦ Landau.sigmaForm (0 : Vel 3) γ v (gradient g v) :=
    measurable_sigmaForm hgr.measurable
  have hSI : Integrable fun v ↦ Landau.sigmaForm (0 : Vel 3) γ v (gradient g v) := by
    refine iD.mono' hSm.aestronglyMeasurable (Filter.Eventually.of_forall fun v ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (Landau.sigmaForm_nonneg v _)]
    exact hSle v
  have hPI : Integrable fun v ↦ (1 + ‖v - 0‖) ^ (γ + 2) * g v ^ 2 := iP
  have hRI : Integrable fun v ↦ (1 + ‖v - 0‖) ^ γ * ‖v - 0‖ ^ 2 * g v ^ 2 := by
    refine iP.mono' (by fun_prop) (Filter.Eventually.of_forall fun v ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_right (Landau.weight_mul_sq_le γ (0 : Vel 3) v) (sq_nonneg _)
  have hgI : Integrable fun v ↦ g v ^ 2 := iG
  have hTI : Integrable fun v ↦
      (1 + ‖v - 0‖) ^ γ * ‖v - 0‖ ^ 2 * g v ^ 2 + Landau.sigmaForm (0 : Vel 3) γ v (gradient g v) :=
    hRI.add hSI
  have hHI : Integrable fun v ↦ ‖v - 0‖ ^ 2 * g v ^ 2 + ‖gradient g v‖ ^ 2 := by
    refine (iP2.add iD0).mono' (by fun_prop) (Filter.Eventually.of_forall fun v ↦ ?_)
    simp only [Pi.add_apply]
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), Real.rpow_two]
    have : ‖v - 0‖ ^ 2 ≤ (1 + ‖v - 0‖) ^ 2 := by gcongr; linarith [norm_nonneg (v - (0 : Vel 3))]
    nlinarith [mul_le_mul_of_nonneg_right this (sq_nonneg (g v))]
  -- pointwise bounds
  have pt_low : ∀ v, c' * ((1 + ‖v - 0‖) ^ γ * ‖v - 0‖ ^ 2 * g v ^ 2 +
      Landau.sigmaForm (0 : Vel 3) γ v (gradient g v)) ≤
      ⟪diffMatrix γ mu v (gradient g v), gradient g v⟫ +
        ⟪diffMatrix γ mu v (kv v), kv v⟫ *
          g v ^ 2 := by
    intro v
    have h1 := hlow' v (gradient g v)
    have h2 := mul_le_mul_of_nonneg_right (hlow' v (kv v)) (sq_nonneg (g v))
    rw [hrad] at h2
    have hS := Landau.sigmaForm_nonneg (u := (0 : Vel 3)) (γ := γ) v (gradient g v)
    have hR : 0 ≤ (1 + ‖v - 0‖) ^ γ * ‖v - 0‖ ^ 2 * g v ^ 2 := by positivity
    have e1 := mul_le_mul_of_nonneg_right hc'1 hS
    have e2 := mul_le_mul_of_nonneg_right hc'2 hR
    have h2' : c * q * ((1 + ‖v - 0‖) ^ γ * ‖v - 0‖ ^ 2 * g v ^ 2) ≤
        ⟪diffMatrix γ mu v
          (kv v), kv v⟫ *
          g v ^ 2 := by
      refine le_trans (le_of_eq ?_) h2; ring
    calc _ = c' * Landau.sigmaForm 0 γ v (gradient g v) +
          c' * ((1 + ‖v - 0‖) ^ γ * ‖v - 0‖ ^ 2 * g v ^ 2) := by ring
      _ ≤ _ := add_le_add (e1.trans h1) (e2.trans h2')
  have pt_up : ∀ v,
      ⟪diffMatrix γ mu v (gradient g v), gradient g v⟫ +
        ⟪diffMatrix γ mu v (kv v), kv v⟫ *
          g v ^ 2 ≤
      K * (1 + q) * ((1 + ‖v - 0‖) ^ (γ + 2) * g v ^ 2 +
        Landau.sigmaForm (0 : Vel 3) γ v (gradient g v)) := by
    intro v
    have h1 := hup v (gradient g v)
    have h2 := mul_le_mul_of_nonneg_right (hup v (kv v)) (sq_nonneg (g v))
    rw [hrad] at h2
    have hw := mul_le_mul_of_nonneg_right (Landau.weight_mul_sq_le γ (0 : Vel 3) v)
      (sq_nonneg (g v))
    have hS := Landau.sigmaForm_nonneg (u := (0 : Vel 3)) (γ := γ) v (gradient g v)
    have hP : 0 ≤ (1 + ‖v - 0‖) ^ (γ + 2) * g v ^ 2 := by positivity
    have e1 := mul_le_mul_of_nonneg_left hw (mul_nonneg hK0 hq.le)
    nlinarith [mul_nonneg hK0 hS, mul_nonneg (mul_nonneg hK0 hq.le) hS, mul_nonneg hK0 hP]
  have pt_P : ∀ v, (1 + ‖v - 0‖) ^ (γ + 2) * g v ^ 2 ≤
      4 * ((1 + ‖v - 0‖) ^ γ * ‖v - 0‖ ^ 2 * g v ^ 2) + 2 ^ (γ + 1) * g v ^ 2 := by
    intro v
    have := mul_le_mul_of_nonneg_right (Landau.weight_le_aux hγ (0 : Vel 3) v) (sq_nonneg (g v))
    linarith
  have pt_H : ∀ v, ‖v - 0‖ ^ 2 * g v ^ 2 + ‖gradient g v‖ ^ 2 ≤
      (1 + ‖v - 0‖) ^ γ * ‖v - 0‖ ^ 2 * g v ^ 2 +
        Landau.sigmaForm (0 : Vel 3) γ v (gradient g v) := by
    intro v
    have hW1 : 1 ≤ (1 + ‖v - 0‖) ^ γ := one_le_rpow (Landau.one_le_weight (0 : Vel 3) v) hγ
    have h1 := Landau.le_sigmaForm (u := (0 : Vel 3)) (γ := γ) v (gradient g v)
    have h2 := mul_le_mul_of_nonneg_right hW1 (sq_nonneg ‖gradient g v‖)
    have h3 := mul_le_mul_of_nonneg_right hW1 (by positivity : 0 ≤ ‖v - 0‖ ^ 2 * g v ^ 2)
    nlinarith
  -- integrated inequalities
  set σ := sigmaNormSq γ 1 (0 : Vel 3) (3 / 5 : ℝ) g
  set IT := ∫ v, ((1 + ‖v - 0‖) ^ γ * ‖v - 0‖ ^ 2 * g v ^ 2 +
    Landau.sigmaForm (0 : Vel 3) γ v (gradient g v))
  set IR := ∫ v, (1 + ‖v - 0‖) ^ γ * ‖v - 0‖ ^ 2 * g v ^ 2
  set IS := ∫ v, Landau.sigmaForm (0 : Vel 3) γ v (gradient g v)
  set IP := ∫ v, (1 + ‖v - 0‖) ^ (γ + 2) * g v ^ 2
  set Ig := ∫ v, g v ^ 2
  have hIT : IT = IR + IS := integral_add hRI hSI
  have hIS0 : 0 ≤ IS := integral_nonneg fun v ↦ Landau.sigmaForm_nonneg v _
  have hIR0 : 0 ≤ IR := integral_nonneg fun v ↦ by positivity
  have hIP0 : 0 ≤ IP := integral_nonneg fun v ↦ by positivity
  have hIg0 : 0 ≤ Ig := integral_nonneg fun v ↦ by positivity
  have hlowI : c' * IT ≤ σ := by
    rw [hsig, ← integral_const_mul]; exact integral_mono (hTI.const_mul c') hsI pt_low
  have hupI : σ ≤ K * (1 + q) * (IP + IS) := by
    rw [hsig, ← integral_add hPI hSI, ← integral_const_mul]
    exact integral_mono hsI ((hPI.add hSI).const_mul _) pt_up
  have hPI' : IP ≤ 4 * IR + 2 ^ (γ + 1) * Ig := by
    have := integral_mono hPI ((hRI.const_mul 4).add (hgI.const_mul _)) pt_P
    simp only [Pi.add_apply] at this
    rwa [integral_add (hRI.const_mul 4) (hgI.const_mul _), integral_const_mul,
      integral_const_mul] at this
  have hHardy : (3 : ℝ) * Ig ≤ IT :=
    (three_mul_integral_sq_le_integral_norm_sub_sq_mul_sq_add hg).trans (integral_mono hHI hTI pt_H)
  have hIg : Ig ≤ IT := le_trans (le_mul_of_one_le_left hIg0 (by norm_num)) hHardy
  have hσ0 : 0 ≤ σ := le_trans (by rw [hIT]; positivity) hlowI
  have h2p : (0 : ℝ) ≤ 2 ^ (γ + 1) := by positivity
  clear_value σ IT IR IS IP Ig C c' q K
  have hX : (0 : ℝ) ≤ 4 + 2 ^ (γ + 1) := by positivity
  have hKq : 0 ≤ K * (1 + q) := mul_nonneg hK0 (by positivity)
  constructor
  · have hA : IP + IS ≤ (4 + 2 ^ (γ + 1)) * IT := by
      have := mul_le_mul_of_nonneg_left hIg h2p
      rw [hIT] at this ⊢; linarith
    have hIT' : IT ≤ σ / c' := (le_div_iff₀ hc').2 (by linarith)
    have hB : (4 + 2 ^ (γ + 1)) * IT ≤ (4 + 2 ^ (γ + 1)) / c' * σ := by
      rw [div_mul_eq_mul_div, mul_div_assoc]; exact mul_le_mul_of_nonneg_left hIT' hX
    have hC : (4 + 2 ^ (γ + 1)) / c' * σ ≤ C * σ := by
      rw [hCdef, add_mul]; linarith [mul_nonneg hKq hσ0]
    linarith
  · refine hupI.trans ?_
    have : 0 ≤ IP + IS := by positivity
    rw [hCdef, add_mul]; linarith [mul_nonneg hC1.le this]

/-- `sigmaForm γ c u V (a • ξ)` equals `a ^ 2 * sigmaForm γ c u V ξ`. -/
theorem sigmaForm_smul_right (c : ℝ) (u V : Vel 3) (a : ℝ) (ξ : Vel 3) :
    sigmaForm γ c u V (a • ξ) = a ^ 2 * sigmaForm γ c u V ξ := by
  simp only [sigmaForm, perpProj_smul_right, real_inner_smul_left, real_inner_smul_right,
    norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  ring

/-- If `X` is measurable, then the map `fun W ↦ sigmaForm γ 1 0 W (X W)` is measurable. -/
theorem measurable_sigmaForm_one {X : Vel 3 → Vel 3} (hX : Measurable X) :
    Measurable fun W ↦ sigmaForm γ 1 0 W (X W) := by
  have : Measurable fun W : Vel 3 ↦ bracket W := continuous_bracket.measurable
  simp only [sigmaForm, perpProj, ringV_one_zero]
  fun_prop

/-- `kappa2` equals `(2 * (3 / 5 : ℝ))⁻¹`. -/
theorem kappa2_eq : kappa2 = (2 * (3 / 5 : ℝ))⁻¹ := by norm_num [kappa2]

/-- `‖G‖²_{σ,µ}` is the generic σ-norm at `µ = M_{1,0,3/5}` (`(2θ)⁻¹ = κ₂`). -/
theorem landauDissNormSq_toReal (hγ : 0 ≤ γ) {G : Vel 3 → ℝ} (hG : IsSchwartzFn G) :
    (landauDissNormSq γ G).toReal = sigmaNormSq γ 1 0 (3 / 5) G := by
  have hMc : Continuous mu := continuous_maxwellian
  have hMi : Integrable fun w ↦ (1 + ‖w‖) ^ (γ + 2) * mu w :=
    integrable_weight_mul_maxwellian (by norm_num) (by linarith)
  have hgr := schwartzFn_continuous_gradient hG
  have hgc := (schwartzFn_contDiff hG (n := 1)).continuous
  have e : ∀ v : Vel 3, ⟪diffMatrix γ mu v (gradient G v), gradient G v⟫ +
      kappa2 ^ 2 * ⟪diffMatrix γ mu v v, v⟫ * G v ^ 2 =
      ⟪diffMatrix γ (maxwellian 1 0 (3 / 5)) v (gradient G v), gradient G v⟫ +
      ⟪diffMatrix γ (maxwellian 1 0 (3 / 5)) v ((2 * (3 / 5 : ℝ))⁻¹ • (v - 0)),
        (2 * (3 / 5 : ℝ))⁻¹ • (v - 0)⟫ * G v ^ 2 := by
    intro v
    rw [sub_zero, diffMatrix_smul_right, real_inner_smul_left, real_inner_smul_right, kappa2_eq]
    simp only [mu]; ring
  rw [landauDissNormSq, sigmaNormSq]
  simp_rw [e]
  rw [integral_eq_lintegral_of_nonneg_ae]
  · exact Filter.Eventually.of_forall fun v ↦ add_nonneg
      (inner_diffMatrix_self_nonneg γ (fun w ↦ (maxwellian_pos one_pos (by norm_num) w).le) _ _)
      (mul_nonneg (inner_diffMatrix_self_nonneg γ
        (fun w ↦ (maxwellian_pos one_pos (by norm_num) w).le) _ _) (sq_nonneg _))
  · have c1 := continuous_diffMatrix_apply (by linarith) hMc.aestronglyMeasurable hMi hgr
    have c2 := continuous_diffMatrix_apply (by linarith) hMc.aestronglyMeasurable hMi
      (X := fun v : Vel 3 ↦ (2 * (3 / 5 : ℝ))⁻¹ • (v - 0)) (by fun_prop)
    exact ((c1.inner hgr).add ((c2.inner (by fun_prop)).mul (hgc.pow 2))).aestronglyMeasurable

/-- The local integral `∫ Λ g² + ⟨∇g, Σ∇g⟩` in reference variables. -/
theorem integral_local_eq_ref {c : ℝ} (hc : 0 < c) (u : Vel 3) (g : Vel 3 → ℝ) :
    ∫ V, (LamLoc γ c u V * g V ^ 2 + sigmaForm γ c u V (gradient g V)) =
      c ^ (γ + 6) * ∫ W, (bracket W ^ (γ + 2) * g (u + c • W) ^ 2 +
        sigmaForm γ 1 0 W (gradient (fun x ↦ g (u + c • x)) W)) := by
  rw [integral_eq_pow_mul_integral_affine u hc, smul_eq_mul, ← integral_const_mul,
    ← integral_const_mul]
  congr 1; funext W
  have hg : gradient g (u + c • W) = c⁻¹ • gradient (fun x ↦ g (u + c • x)) W := by
    rw [gradient_affine, smul_smul, inv_mul_cancel₀ hc.ne', one_smul]
  rw [hg, LamLoc, sigmaForm_eq_ref, ringV_add_smul hc.ne', sigmaForm_smul_right]
  have h5 : c ^ (γ + 5) = c ^ (γ + 3) * c ^ 2 := by
    rw [show (γ + 5) = (γ + 3) + 2 by ring, Real.rpow_add hc, Real.rpow_two]
  have h6 : c ^ 3 * c ^ (γ + 3) = c ^ (γ + 6) := by
    rw [Implosion.pow_three_mul_rpow hc]; ring_nf
  rw [h5, ← h6]
  field_simp

/-- Comparison of the `bracket`- and `(1 + |·|)`-weighted reference integrals. -/
theorem ref_integrals_comparable (hγ : 0 ≤ γ) {G : Vel 3 → ℝ} (hG : IsSchwartzFn G) :
    Integrable (fun W ↦ bracket W ^ (γ + 2) * G W ^ 2 + sigmaForm γ 1 0 W (gradient G W)) ∧
    ∫ W, (bracket W ^ (γ + 2) * G W ^ 2 + sigmaForm γ 1 0 W (gradient G W)) ≤
      (∫ W, (1 + ‖W - 0‖) ^ (γ + 2) * G W ^ 2) + ∫ W, Landau.sigmaForm 0 γ W (gradient G W) ∧
    (∫ W, (1 + ‖W - 0‖) ^ (γ + 2) * G W ^ 2) + ∫ W, Landau.sigmaForm 0 γ W (gradient G W) ≤
      √2 ^ (γ + 2) * ∫ W, (bracket W ^ (γ + 2) * G W ^ 2 + sigmaForm γ 1 0 W (gradient G W)) := by
  have hgr := schwartzFn_continuous_gradient hG
  have hgc := (schwartzFn_contDiff hG (n := 1)).continuous
  have iP := integrable_weight_mul_sq_of_decay hgc (γ + 2) (schwartzFn_decay hG)
  have iD := integrable_weight_mul_sq_of_decay hgr.norm (γ + 2) (schwartzFn_decay_norm_gradient hG)
  have hSm : Measurable fun v ↦ Landau.sigmaForm 0 γ v (gradient G v) :=
    measurable_sigmaForm hgr.measurable
  have iS : Integrable fun v ↦ Landau.sigmaForm 0 γ v (gradient G v) := by
    refine iD.mono' hSm.aestronglyMeasurable (Filter.Eventually.of_forall fun v ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (Landau.sigmaForm_nonneg v _)]
    exact Landau.sigmaForm_le v _
  have hjc : Continuous fun W : Vel 3 ↦ bracket W ^ (γ + 2) :=
    continuous_bracket.rpow_const fun W ↦ Or.inl (bracket_pos W).ne'
  have hj1 : ∀ W : Vel 3, bracket W ^ (γ + 2) ≤ (1 + ‖W - 0‖) ^ (γ + 2) := fun W ↦
    Real.rpow_le_rpow (bracket_pos W).le (by simpa using bracket_le_one_add W) (by linarith)
  have hj0 : ∀ W : Vel 3, 0 ≤ bracket W ^ (γ + 2) := fun W ↦
      (Real.rpow_pos_of_pos (bracket_pos W) _).le
  have iJ1 : Integrable fun W ↦ bracket W ^ (γ + 2) * G W ^ 2 := by
    refine iP.mono' (hjc.mul (hgc.pow 2)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun W ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hj0 W) (sq_nonneg _))]
    exact mul_le_mul_of_nonneg_right (hj1 W) (sq_nonneg _)
  have iJ2 : Integrable fun W ↦ sigmaForm γ 1 0 W (gradient G W) := by
    refine iS.mono' (measurable_sigmaForm_one hgr.measurable).aestronglyMeasurable
      (Filter.Eventually.of_forall fun W ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sigmaForm_nonneg_loc 1 zero_le_one 0 W _)]
    exact sigmaForm_le_gen hγ W _
  have hK₂ : (1 : ℝ) ≤ √2 ^ (γ + 2) :=
    Real.one_le_rpow (by rw [Real.le_sqrt] <;> norm_num) (by linarith)
  refine ⟨iJ1.add iJ2, ?_, ?_⟩
  · rw [integral_add iJ1 iJ2]
    exact add_le_add (integral_mono iJ1 iP fun W ↦ mul_le_mul_of_nonneg_right (hj1 W)
      (sq_nonneg _)) (integral_mono iJ2 iS fun W ↦ sigmaForm_le_gen hγ W _)
  · rw [integral_add iJ1 iJ2, mul_add, ← integral_const_mul, ← integral_const_mul]
    refine add_le_add (integral_mono iP (iJ1.const_mul _) fun W ↦ ?_)
      (integral_mono iS (iJ2.const_mul _) fun W ↦ gen_le_sigmaForm hγ W _)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (one_add_norm_rpow_le (by linarith) W) (sq_nonneg _)


/-- **(5.3)**, case `i = 2`. -/
theorem deriv_diffMatrix_sqrtM1_le_2 (hγ : 0 ≤ γ) (N : ℝ) (hN : 0 ≤ N) :
    ∃ C : ℝ, ∀ c, 0 < c → ∀ (u : Vel 3) (f : Vel 3 → ℝ), IsSchwartzFn f → ∀ V w : Vel 3,
      ‖w‖ ≤ 1 →
      ‖iteratedFDeriv ℝ 2 (fun V' ↦ diffMatrix γ (fun W ↦ √(M1loc c u W) * f W) V' w) V‖ ≤
        C * wL2 N c u f * c ^ (γ + 2 - (2 : ℕ)) * bracket (ringV c u V) ^ (γ + 2 - (2 : ℕ)) := by
  obtain ⟨K, hK0, hK⟩ := norm_fderiv_fderiv_diffMatrix_le hγ
  refine ⟨K * momB γ N * √2 ^ γ, fun c hc u f hf V w hw ↦ ?_⟩
  rw [show γ + 2 - ((2 : ℕ) : ℝ) = γ by push_cast; ring]
  obtain ⟨hi0, hm0⟩ := ref_moment_le hc u hf hN (k := γ) (by linarith)
  obtain ⟨hi2, -⟩ := ref_moment_le hc u hf hN (k := γ + 2) (by linarith)
  set G : Vel 3 → ℝ := fun x ↦ √(mu x) * f (u + c • x) with hG
  have hF := isSchwartzFn_ref hf hc.ne' u
  have hGc : Continuous G := (continuous_maxwellian.sqrt).mul (Implosion.IsSchwartzFn.continuous_lb
      hF)
  have hi2' : Integrable fun x : Vel 3 ↦ (1 + ‖x‖) ^ (γ + 2) * G x := by
    simpa only [sub_zero] using hi2
  have hγ' : -1 < γ := by linarith
  set AG : Vel 3 → Vel 3 →L[ℝ] Vel 3 := fderiv ℝ (fun y ↦ diffMatrix γ G y w)
  have hAGd : ∀ y, HasFDerivAt (fun y ↦ diffMatrix γ G y w) (AG y) y := fun y ↦
    ((contDiff_diffMatrix hγ' hGc.aestronglyMeasurable hi2' w).differentiable one_ne_zero
      y).hasFDerivAt
  obtain ⟨hD2, hD2b⟩ := hK hGc.aestronglyMeasurable hi2' (ringV c u V) w
  set s : ℝ := c ^ (γ + 5) * √((c ^ 3)⁻¹) with hs
  have hcp : 0 ≤ s := by positivity
  set M : Vel 3 →L[ℝ] Vel 3 := c⁻¹ • ContinuousLinearMap.id ℝ (Vel 3) with hM
  have hMn : ‖M‖ ≤ c⁻¹ := by
    refine (norm_smul_le c⁻¹ (ContinuousLinearMap.id ℝ (Vel 3))).trans ?_
    rw [Real.norm_eq_abs, abs_of_pos (inv_pos.2 hc)]
    exact mul_le_of_le_one_right (inv_pos.2 hc).le ContinuousLinearMap.norm_id_le
  set Ψ : (Vel 3 →L[ℝ] Vel 3) →L[ℝ] (Vel 3 →L[ℝ] Vel 3) :=
    s • (ContinuousLinearMap.compL ℝ (Vel 3) (Vel 3) (Vel 3)).flip M with hΨ
  have hΨn : ‖Ψ‖ ≤ s * c⁻¹ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun L ↦ ?_
    simp only [hΨ, FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.flip_apply,
      ContinuousLinearMap.compL_apply, norm_smul, Real.norm_eq_abs, abs_of_nonneg hcp]
    calc s * ‖L.comp M‖ ≤ s * (‖L‖ * ‖M‖) := by
          gcongr; exact ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ s * (‖L‖ * c⁻¹) := by gcongr
      _ = s * c⁻¹ * ‖L‖ := by ring
  have hfun : (fun V' ↦ diffMatrix γ (fun W ↦ √(M1loc c u W) * f W) V' w) =
      fun V' ↦ s • (fun y ↦ diffMatrix γ G y w) (ringV c u V') :=
    funext fun V' ↦ diffMatrix_sqrtM1_eq_ref hc u f V' w
  have hF1 : fderiv ℝ (fun V' ↦ s • (fun y ↦ diffMatrix γ G y w) (ringV c u V')) =
      fun V' ↦ Ψ (AG (ringV c u V')) := by
    funext V'
    have h1 : HasFDerivAt (fun V' ↦ s • (fun y ↦ diffMatrix γ G y w) (ringV c u V'))
        (s • (AG (ringV c u V')).comp (c⁻¹ • ContinuousLinearMap.id ℝ (Vel 3))) V' :=
      ((hAGd (ringV c u V')).comp V' (hasFDerivAt_ringV c u V')).const_smul s
    rw [h1.fderiv]
    simp only [hΨ, FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.flip_apply,
      ContinuousLinearMap.compL_apply, hM]
  have hD : HasFDerivAt (fun V' ↦ Ψ (AG (ringV c u V')))
      (Ψ.comp ((fderiv ℝ AG (ringV c u V)).comp (c⁻¹ • ContinuousLinearMap.id ℝ (Vel 3)))) V :=
    Ψ.hasFDerivAt.comp V (hD2.hasFDerivAt.comp V (hasFDerivAt_ringV c u V))
  rw [hfun, show (2 : ℕ) = 1 + 1 from rfl, ← norm_iteratedFDeriv_fderiv,
    norm_iteratedFDeriv_one, hF1, hD.fderiv]
  have hm0' : ∫ x, (1 + ‖x‖) ^ γ * |G x| ≤ momB γ N * √((c ^ 3)⁻¹) * wL2 N c u f := by
    simpa only [sub_zero] using hm0
  have hJ : (1 + ‖ringV c u V‖) ^ γ ≤ √2 ^ γ * bracket (ringV c u V) ^ γ := by
    simpa only [sub_zero] using one_add_norm_rpow_le hγ (ringV c u V)
  have hB := momB_nonneg γ N
  have hL := wL2_nonneg N c u f
  have hj := (Real.rpow_pos_of_pos (bracket_pos (ringV c u V)) γ).le
  have hD2' : ‖fderiv ℝ AG (ringV c u V)‖ ≤
      K * (√2 ^ γ * bracket (ringV c u V) ^ γ) * 1 * (momB γ N * √((c ^ 3)⁻¹) * wL2 N c u f) := by
    refine hD2b.trans ?_
    have h0 : 0 ≤ K * (√2 ^ γ * bracket (ringV c u V) ^ γ) := by positivity
    exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hJ hK0) hw (norm_nonneg _) h0) hm0'
      (integral_nonneg fun _ ↦ by positivity) (by simpa using h0)
  have hci : 0 < c⁻¹ := inv_pos.2 hc
  calc ‖Ψ.comp ((fderiv ℝ AG (ringV c u V)).comp (c⁻¹ • ContinuousLinearMap.id ℝ (Vel 3)))‖
      ≤ ‖Ψ‖ * (‖fderiv ℝ AG (ringV c u V)‖ * ‖M‖) :=
        (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
    _ ≤ (s * c⁻¹) * ((K * (√2 ^ γ * bracket (ringV c u V) ^ γ) * 1 *
          (momB γ N * √((c ^ 3)⁻¹) * wL2 N c u f)) * c⁻¹) := by gcongr
    _ = K * momB γ N * √2 ^ γ * wL2 N c u f *
          ((c ^ (γ + 2 + 3) * (√((c ^ 3)⁻¹) * √((c ^ 3)⁻¹))) * (c⁻¹ * c⁻¹)) *
          bracket (ringV c u V) ^ γ := by
        rw [hs, show γ + 2 + 3 = γ + 5 by ring]; ring
    _ = _ := by
        rw [sqrt_inv_pow_three_sq hc, inv_pow, rpow_add_five_mul_inv hc,
          show γ + 2 = γ + 1 + 1 by ring, Real.rpow_add_one hc.ne', Real.rpow_add_one hc.ne']
        field_simp


/-- **BCGJVY Lemma 5.1, (5.2a)**: `|ξᵀ A[M₁^{1/2} f](V) ξ| ≲_N c^{−3} ‖⟨V̊⟩^{−N} f‖_{L²} ξᵀΣξ`,
uniformly in the local Maxwellian. -/
theorem diffMatrix_sqrtM1_le (hγ : 0 ≤ γ) (N : ℝ) (hN : 0 ≤ N) : ∃ C : ℝ, ∀ c, 0 < c →
    ∀ (u : Vel 3) (f : Vel 3 → ℝ), IsSchwartzFn f → ∀ V ξ : Vel 3,
      |⟪diffMatrix γ (fun W ↦ √(M1loc c u W) * f W) V ξ, ξ⟫| ≤
        C * c⁻¹ ^ 3 * wL2 N c u f * sigmaForm γ c u V ξ := by
  refine ⟨16 * (momB (γ + 2) N + momB (γ + 4) N) * √2 ^ (γ + 2),
    fun c hc u f hf V ξ ↦ ?_⟩
  set G : Vel 3 → ℝ := fun x ↦ √(mu x) * f (u + c • x) with hG
  have hF := isSchwartzFn_ref hf hc.ne' u
  have hGc : Continuous G := (continuous_maxwellian.sqrt).mul (Implosion.IsSchwartzFn.continuous_lb
      hF)
  obtain ⟨hi2, hm2⟩ := ref_moment_le hc u hf hN (k := γ + 2) (by linarith)
  obtain ⟨hi4, hm4⟩ := ref_moment_le hc u hf hN (k := γ + 4) (by linarith)
  have hi2' : Integrable fun w : Vel 3 ↦ (1 + ‖w - 0‖) ^ (γ + 2) * (‖w - 0‖ ^ 2 * G w) := by
    refine hi4.norm.mono' (Continuous.aestronglyMeasurable (by
      have : Continuous fun w : Vel 3 ↦ (1 + ‖w - 0‖) ^ (γ + 2) :=
        Continuous.rpow_const (by fun_prop) fun w ↦ Or.inl (by positivity)
      exact this.mul ((by fun_prop : Continuous fun w : Vel 3 ↦ ‖w - 0‖ ^ 2).mul hGc)))
      (Filter.Eventually.of_forall fun w ↦ ?_)
    have hW : 0 < 1 + ‖w - 0‖ := by positivity
    simp only [hG, Real.norm_eq_abs, abs_mul, abs_pow, abs_norm,
      abs_of_pos (Real.rpow_pos_of_pos hW _)]
    have := weight_sq_le (γ + 2) w (by positivity : 0 ≤ |√(mu w)| * |f (u + c • w)|)
    rw [show γ + 2 + 2 = γ + 4 by ring] at this
    exact this
  have hK := abs_inner_diffMatrix_le_aniso (γ := γ) (f := G) (a := 0) (by linarith)
    hGc.aestronglyMeasurable hi2 hi2' (ringV c u V) ξ
  -- the second moment is bounded by the `γ + 4` moment
  have hm2' : ∫ w, (1 + ‖w - 0‖) ^ (γ + 2) * (‖w - 0‖ ^ 2 * |G w|) ≤
      ∫ w, (1 + ‖w - 0‖) ^ (γ + 4) * |G w| := by
    have h1 := integrable_weight_mul_abs hi2'
    simp only [abs_mul, abs_pow, abs_norm] at h1
    refine integral_mono h1 (integrable_weight_mul_abs hi4) fun w ↦ ?_
    have := weight_sq_le (γ + 2) w (abs_nonneg (G w))
    rw [show γ + 2 + 2 = γ + 4 by ring] at this
    exact this
  have hK' : |⟪diffMatrix γ G (ringV c u V) ξ, ξ⟫| ≤
      16 * ((∫ w, (1 + ‖w - 0‖) ^ (γ + 2) * |G w|) +
        ∫ w, (1 + ‖w - 0‖) ^ (γ + 2) * (‖w - 0‖ ^ 2 * |G w|)) *
        Landau.sigmaForm 0 γ (ringV c u V) ξ := hK
  have hSG := gen_le_sigmaForm hγ (ringV c u V) ξ
  have hSG0 : 0 ≤ Landau.sigmaForm 0 γ (ringV c u V) ξ := Landau.sigmaForm_nonneg _ _
  have hm : (∫ w, (1 + ‖w - 0‖) ^ (γ + 2) * |G w|) +
      ∫ w, (1 + ‖w - 0‖) ^ (γ + 2) * (‖w - 0‖ ^ 2 * |G w|) ≤
      (momB (γ + 2) N + momB (γ + 4) N) * √((c ^ 3)⁻¹) * wL2 N c u f := by
    have := hm2'.trans hm4
    have h2 : ∫ w, (1 + ‖w - 0‖) ^ (γ + 2) * |G w| ≤
        momB (γ + 2) N * √((c ^ 3)⁻¹) * wL2 N c u f := hm2
    linarith
  have hm0 : 0 ≤ (∫ w, (1 + ‖w - 0‖) ^ (γ + 2) * |G w|) +
      ∫ w, (1 + ‖w - 0‖) ^ (γ + 2) * (‖w - 0‖ ^ 2 * |G w|) :=
    add_nonneg (integral_nonneg fun w ↦ by positivity) (integral_nonneg fun w ↦ by positivity)
  have hcp : 0 ≤ c ^ (γ + 5) * √((c ^ 3)⁻¹) := by positivity
  rw [diffMatrix_sqrtM1_eq_ref hc u f V ξ, real_inner_smul_left, abs_mul, abs_of_nonneg hcp,
    sigmaForm_eq_ref]
  have hsq := sqrt_inv_pow_three_sq hc
  have hB : 0 ≤ momB (γ + 2) N + momB (γ + 4) N := add_nonneg (momB_nonneg _ _) (momB_nonneg _ _)
  have hw := wL2_nonneg N c u f
  calc c ^ (γ + 5) * √((c ^ 3)⁻¹) * |⟪diffMatrix γ G (ringV c u V) ξ, ξ⟫|
      ≤ c ^ (γ + 5) * √((c ^ 3)⁻¹) * (16 * ((momB (γ + 2) N + momB (γ + 4) N) *
          √((c ^ 3)⁻¹) * wL2 N c u f) * (√2 ^ (γ + 2) * sigmaForm γ 1 0 (ringV c u V) ξ)) := by
        refine mul_le_mul_of_nonneg_left (hK'.trans ?_) hcp
        gcongr
    _ = 16 * (momB (γ + 2) N + momB (γ + 4) N) * √2 ^ (γ + 2) *
          (√((c ^ 3)⁻¹) * √((c ^ 3)⁻¹)) * wL2 N c u f *
          (c ^ (γ + 5) * sigmaForm γ 1 0 (ringV c u V) ξ) := by ring
    _ = _ := by rw [hsq]

/-- **BCGJVY Lemma 5.1, (5.2b)**: `Σ/C₀ ⪯ A[M] ⪯ C₀ Σ`. -/
theorem diffMatrix_M_comparable (hγ : 0 ≤ γ) : ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∀ c, 0 < c → ∀ u V ξ : Vel 3,
    sigmaForm γ c u V ξ / C₀ ≤ ⟪diffMatrix γ (Mloc c u) V ξ, ξ⟫ ∧
      ⟪diffMatrix γ (Mloc c u) V ξ, ξ⟫ ≤ C₀ * sigmaForm γ c u V ξ := by
  obtain ⟨C₀, hC₀, h⟩ := diffMatrix_mu_comparable hγ
  refine ⟨C₀, hC₀, fun c hc u V ξ ↦ ?_⟩
  have hM : (fun x ↦ Mloc c u (u + c • x)) = mu := funext (Mloc_add_smul hc u)
  have e : ⟪diffMatrix γ (Mloc c u) V ξ, ξ⟫ =
      c ^ (γ + 5) * ⟪diffMatrix γ mu (ringV c u V) ξ, ξ⟫ := by
    rw [diffMatrix_eq_ref hc u, hM, real_inner_smul_left]
  obtain ⟨h1, h2⟩ := h (ringV c u V) ξ
  have hp : 0 < c ^ (γ + 5) := Real.rpow_pos_of_pos hc _
  rw [e, sigmaForm_eq_ref]
  constructor
  · rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left h1 hp.le
  · rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left h2 hp.le

/-- **BCGJVY Lemma 5.1, (5.3)** (velocity derivatives, `j = 0`): for `i ≤ 2`,
`|∇ⁱ_V A[M₁^{1/2} f](V)| ≲_N ‖⟨V̊⟩^{−N} f‖_{L²} c^{γ+2−i} ⟨V̊⟩^{γ+2−i}`. -/
theorem deriv_diffMatrix_sqrtM1_le (hγ : 0 ≤ γ) (N : ℝ) (hN : 0 ≤ N) (i : ℕ) (hi : i ≤ 2) :
    ∃ C : ℝ, ∀ c, 0 < c → ∀ (u : Vel 3) (f : Vel 3 → ℝ), IsSchwartzFn f → ∀ V w : Vel 3,
      ‖w‖ ≤ 1 →
      ‖iteratedFDeriv ℝ i (fun V' ↦ diffMatrix γ (fun W ↦ √(M1loc c u W) * f W) V' w) V‖ ≤
        C * wL2 N c u f * c ^ (γ + 2 - i) * bracket (ringV c u V) ^ (γ + 2 - i) := by
  rcases Nat.lt_or_ge i 2 with h | h
  · exact deriv_diffMatrix_sqrtM1_le_01 hγ N hN i (by omega)
  · obtain rfl : i = 2 := by omega
    exact deriv_diffMatrix_sqrtM1_le_2 hγ N hN

/-- **BCGJVY Corollary 5.3, (5.8)**: `‖g‖²_σ ≍ ∫ Λ g² + ⟨∇_V g, Σ ∇_V g⟩ dV` (Guo, Corollary 1). -/
theorem sigmaLocSq_comparable (hγ : 0 ≤ γ) : ∃ C : ℝ, 1 ≤ C ∧ ∀ c, 0 < c → ∀ (u : Vel 3)
    (g : Vel 3 → ℝ), IsSchwartzFn g →
      (sigmaLocSq γ c u g).toReal ≤
        C * ∫ V, (LamLoc γ c u V * g V ^ 2 + sigmaForm γ c u V (gradient g V)) ∧
      ∫ V, (LamLoc γ c u V * g V ^ 2 + sigmaForm γ c u V (gradient g V)) ≤
        C * (sigmaLocSq γ c u g).toReal := by
  obtain ⟨C₁, hC₁, h⟩ := exists_sigmaRef_equiv hγ
  have hK₂ : (1 : ℝ) ≤ √2 ^ (γ + 2) :=
    Real.one_le_rpow (by rw [Real.le_sqrt] <;> norm_num) (by linarith)
  refine ⟨max 1 (C₁ * √2 ^ (γ + 2)), le_max_left _ _, fun c hc u g hg ↦ ?_⟩
  have hG := isSchwartzFn_ref hg hc.ne' u
  obtain ⟨h1, h2⟩ := h _ hG
  obtain ⟨-, hJQ, hQJ⟩ := ref_integrals_comparable hγ hG
  have hσ : (sigmaLocSq γ c u g).toReal =
      c ^ (γ + 6) * sigmaNormSq γ 1 0 (3 / 5) fun x ↦ g (u + c • x) := by
    rw [sigmaLocSq, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
      landauDissNormSq_toReal hγ hG]
  rw [hσ, integral_local_eq_ref hc u g]
  set σ := sigmaNormSq γ 1 0 (3 / 5) fun x ↦ g (u + c • x)
  set J := ∫ W, (bracket W ^ (γ + 2) * g (u + c • W) ^ 2 +
    sigmaForm γ 1 0 W (gradient (fun x ↦ g (u + c • x)) W))
  set Q := (∫ W, (1 + ‖W - 0‖) ^ (γ + 2) * g (u + c • W) ^ 2) +
    ∫ W, Landau.sigmaForm 0 γ W (gradient (fun x ↦ g (u + c • x)) W)
  have hcp : 0 < c ^ (γ + 6) := Real.rpow_pos_of_pos hc _
  have hQ0 : 0 ≤ Q := by
    refine add_nonneg (integral_nonneg fun W ↦ by positivity)
      (integral_nonneg fun W ↦ Landau.sigmaForm_nonneg _ _)
  have hσ0 : 0 ≤ σ := by
    have : 0 ≤ C₁ * σ := le_trans hQ0 h1
    exact (mul_nonneg_iff_of_pos_left hC₁).1 this
  have hM1 : C₁ * √2 ^ (γ + 2) ≤ max 1 (C₁ * √2 ^ (γ + 2)) := le_max_right _ _
  have hM2 : C₁ ≤ max 1 (C₁ * √2 ^ (γ + 2)) :=
    (le_mul_of_one_le_right hC₁.le hK₂).trans hM1
  constructor
  · calc c ^ (γ + 6) * σ ≤ c ^ (γ + 6) * (C₁ * (√2 ^ (γ + 2) * J)) := by
          gcongr; exact h2.trans (mul_le_mul_of_nonneg_left hQJ hC₁.le)
      _ = (C₁ * √2 ^ (γ + 2)) * (c ^ (γ + 6) * J) := by ring
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_right hM1 (mul_nonneg hcp.le ?_)
          exact integral_nonneg fun W ↦ add_nonneg
            (mul_nonneg (Real.rpow_pos_of_pos (bracket_pos W) _).le (sq_nonneg _))
            (sigmaForm_nonneg_loc 1 zero_le_one 0 W _)
  · calc c ^ (γ + 6) * J ≤ c ^ (γ + 6) * (C₁ * σ) := by gcongr; exact hJQ.trans h1
      _ = C₁ * (c ^ (γ + 6) * σ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hM2 (by positivity)

end KineticTheory.Landau.Implosion
