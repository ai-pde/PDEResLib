import PDEResearchLib.KineticTheory.Landau.Implosion.CollisionEnergy.LocalMaxwellian
import PDEResearchLib.KineticTheory.Landau.Trilinear.Lemma54

/-!
# The decomposition (5.10) of the Landau operator at a local Maxwellian (BCGJVY §5)

`Nloc`: the decomposition (5.10) of `N(f, g) = M₁^{−1/2}Q(M₁^{1/2}f, M₁^{1/2}g)` into `N₁, …, N₆`;
product rules and integrations by parts against Schwartz functions, pointwise facts, rapid decay,
local coefficient bounds, polynomial bounds. Upstream of `Instance.lean`.
-/

open MeasureTheory Real Set Finset
open scoped RealInnerProductSpace ENNReal SchwartzMap

noncomputable section

namespace KineticTheory.Landau.Implosion

open KineticTheory.Implosion
open PDEResLib (bracket bracket_pos bracket_rpow_pos bracket_sq norm_le_bracket one_le_bracket)

variable {γ : ℝ}

/-- The standard orthonormal coordinate basis of velocity space. -/
local notation "𝔟" => EuclideanSpace.basisFun (Fin 3) ℝ

/-! ### The decomposition (5.10) and Lemma 5.4 -/

/-- `A[M₁^{1/2} f]` acting on `w`. -/
def Aloc (γ c : ℝ) (u : Vel 3) (f : Vel 3 → ℝ) (V w : Vel 3) : Vel 3 :=
  diffMatrix γ (fun W => √(M1loc c u W) * f W) V w

/-- `div A[M₁^{1/2} f] = b[M₁^{1/2} f]` (`∇·Φ = kernelDiv`). -/
def bloc (γ c : ℝ) (u : Vel 3) (f : Vel 3 → ℝ) (V : Vel 3) : Vel 3 :=
  drift γ (fun W => √(M1loc c u W) * f W) V

/-- The local nonlinear operator `N(f, g) = M₁^{−1/2} Q(M₁^{1/2} f, M₁^{1/2} g)` (2.22b). -/
def nonlinLoc (γ c : ℝ) (u : Vel 3) (f g : Vel 3 → ℝ) (V : Vel 3) : ℝ :=
  (√(M1loc c u V))⁻¹ * collision γ (fun W => √(M1loc c u W) * f W)
    (fun W => √(M1loc c u W) * g W) V

/-- **The six pieces (5.10)** `N₁, …, N₆` (indexed `0, …, 5`):
`N₁ = div(A∇g)`, `N₂ = −div(div A · g)`, `N₃ = −κ₂c⁻¹ div(A V̊ g)`, `N₄ = −κ₂c⁻¹ V̊ᵀA∇g`,
`N₅ = κ₂²c⁻² g V̊ᵀAV̊`, `N₆ = κ₂c⁻¹ g div A · V̊`, with `A = A[M₁^{1/2} f]`. -/
def Nloc (γ c : ℝ) (u : Vel 3) (i : Fin 6) (f g : Vel 3 → ℝ) (V : Vel 3) : ℝ :=
  match i with
  | 0 => divergence (fun V' => Aloc γ c u f V' (gradient g V')) V
  | 1 => -divergence (fun V' => g V' • bloc γ c u f V') V
  | 2 => -(kappa2 * c⁻¹) * divergence (fun V' => g V' • Aloc γ c u f V' (ringV c u V')) V
  | 3 => -(kappa2 * c⁻¹) * ⟪ringV c u V, Aloc γ c u f V (gradient g V)⟫
  | 4 => kappa2 ^ 2 * c⁻¹ ^ 2 * g V * ⟪ringV c u V, Aloc γ c u f V (ringV c u V)⟫
  | 5 => kappa2 * c⁻¹ * g V * ⟪bloc γ c u f V, ringV c u V⟫

/-! #### Auxiliary for (5.10) and Lemma 5.4: product rules, integrations by parts against
Schwartz functions, pointwise coefficient bounds (from (5.2a), (5.3), Corollary 5.2). -/

/-- Product rule for the divergence: `∇ · (s Ψ) = s ∇ · Ψ + ⟪∇s, Ψ⟫`. -/
theorem divergence_smul_eq {s : Vel 3 → ℝ} {Ψ : Vel 3 → Vel 3} {v : Vel 3}
    (hs : DifferentiableAt ℝ s v) (hΨ : DifferentiableAt ℝ Ψ v) :
    divergence (fun x => s x • Ψ x) v = s v * divergence Ψ v + ⟪gradient s v, Ψ v⟫ := by
  have h : fderiv ℝ (fun x => s x • Ψ x) v =
      s v • fderiv ℝ Ψ v + (fderiv ℝ s v).smulRight (Ψ v) :=
    (hs.hasFDerivAt.smul hΨ.hasFDerivAt).fderiv
  rw [divergence, h, divergence, inner_gradient_left]
  simp only [ContinuousLinearMap.toLinearMap_add, ContinuousLinearMap.toLinearMap_smul, map_add,
    map_smul,
    smul_eq_mul]
  congr 1
  exact LinearMap.trace_smulRight (fderiv ℝ s v : Vel 3 →ₗ[ℝ] ℝ) (Ψ v)

/-- `M₁^{1/2} f` is Schwartz for Schwartz `f`. -/
theorem isSchwartzFn_sqrtM1loc_mul {c : ℝ} (hc : 0 < c) (u : Vel 3) {f : Vel 3 → ℝ}
    (hf : IsSchwartzFn f) : IsSchwartzFn fun W => √(M1loc c u W) * f W := by
  have h1 := isSchwartzFn_sqrt_mu_mul (isSchwartzFn_ref hf hc.ne' u)
  have h2 := isSchwartzFn_comp_smul (isSchwartzFn_comp_add h1 (-(c⁻¹ • u))) (inv_ne_zero hc.ne')
  have h3 := isSchwartzFn_const_mul h2 (√((c ^ 3)⁻¹))
  convert h3 using 1
  funext W
  have e : c⁻¹ • W + -(c⁻¹ • u) = ringV c u W := by simp [ringV, sub_eq_add_neg]
  simp only [e]
  rw [← mul_assoc, ← sqrt_M1loc_add_smul hc, add_smul_ringV hc.ne']

/-- Weighted integrability of Schwartz functions and their gradients. -/
theorem schwartzFn_integrable_weight {F : Vel 3 → ℝ} (hF : IsSchwartzFn F) (k : ℝ) :
    Integrable (fun w => (1 + ‖w‖) ^ k * F w) ∧
      Integrable (fun w => (1 + ‖w‖) ^ k * ‖gradient F w‖) := by
  have hFc := (schwartzFn_contDiff hF (n := 1)).continuous
  have hgr := schwartzFn_continuous_gradient hF
  have hW : Continuous fun w : Vel 3 => (1 + ‖w‖) ^ k :=
    Continuous.rpow_const (by fun_prop) fun w => Or.inl (by positivity)
  obtain ⟨C₁, hC₁, h₁⟩ := schwartzFn_decay hF (k + 4)
  obtain ⟨C₂, hC₂, h₂⟩ := schwartzFn_decay_gradient hF (k + 4)
  refine ⟨integrable_of_decay (C := C₁) (hW.mul hFc).aestronglyMeasurable fun w => ?_,
    integrable_of_decay (C := C₂) (hW.mul hgr.norm).aestronglyMeasurable fun w => ?_⟩
  · rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity), ← weight_mul_decay k w]
    calc (1 + ‖w‖) ^ k * |F w| ≤ (1 + ‖w‖) ^ k * (C₁ * (1 + ‖w‖) ^ (-(k + 4))) := by
          gcongr; exact h₁ w
      _ = _ := by ring
  · rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity), abs_norm,
      ← weight_mul_decay k w]
    calc (1 + ‖w‖) ^ k * ‖gradient F w‖ ≤ (1 + ‖w‖) ^ k * (C₂ * (1 + ‖w‖) ^ (-(k + 4))) := by
          gcongr; exact h₂ w
      _ = _ := by ring

/-- `V ↦ A[F](V) X(V)` is `C¹` for `C¹` fields `X`. -/
theorem contDiff_diffMatrix_field (hγ : -1 < γ) {F : Vel 3 → ℝ} (hF : AEStronglyMeasurable F)
    (hFi : Integrable fun w => (1 + ‖w‖) ^ (γ + 2) * F w) {X : Vel 3 → Vel 3}
    (hX : ContDiff ℝ 1 X) : ContDiff ℝ 1 fun V => diffMatrix γ F V (X V) := by
  have e : (fun V => diffMatrix γ F V (X V)) = fun V => ∑ j,
      ⟪EuclideanSpace.basisFun (Fin 3) ℝ j, X V⟫ •
        diffMatrix γ F V (EuclideanSpace.basisFun (Fin 3) ℝ j) :=
    funext fun V => diffMatrix_eq_sum_basis hγ hF hFi V (X V)
  rw [e]
  exact ContDiff.sum fun j _ => (contDiff_const.inner ℝ hX).smul (contDiff_diffMatrix hγ hF hFi _)

/-- If `F` is differentiable at `v` and `G` is differentiable at `v`, then `divergence (fun x => F
x - G x) v` equals `divergence F v - divergence G v`. -/
theorem divergence_sub {F G : Vel 3 → Vel 3} {v : Vel 3} (hF : DifferentiableAt ℝ F v)
    (hG : DifferentiableAt ℝ G v) :
    divergence (fun x => F x - G x) v = divergence F v - divergence G v := by
  simp only [divergence, fderiv_fun_sub hF hG, ContinuousLinearMap.toLinearMap_sub, map_sub]

/-- `ringV c u` is continuously differentiable. -/
theorem contDiff_ringV (c : ℝ) (u : Vel 3) : ContDiff ℝ 1 (ringV c u) := by
  unfold ringV; fun_prop

/-- If `0 < c`, then `(2 * (3 / 5 * c ^ 2))⁻¹ • (V - u)` equals `(kappa2 * c⁻¹) • ringV c u V`. -/
theorem two_theta_inv_smul {c : ℝ} (hc : 0 < c) (u V : Vel 3) :
    (2 * (3 / 5 * c ^ 2))⁻¹ • (V - u) = (kappa2 * c⁻¹) • ringV c u V := by
  rw [ringV, smul_smul, kappa2]
  congr 1
  field_simp
  ring

/-! ### Pointwise facts for Lemma 5.4 -/

/-- `sigmaForm γ 1 0 x (ξ + η)` is bounded above by `2 * sigmaForm γ 1 0 x ξ + 2 * sigmaForm γ 1 0
x η`. -/
theorem sigmaForm_one_add_le (x ξ η : Vel 3) :
    sigmaForm γ 1 0 x (ξ + η) ≤ 2 * sigmaForm γ 1 0 x ξ + 2 * sigmaForm γ 1 0 x η := by
  simp only [sigmaForm_one_zero]
  set n := unitDir (0 : Vel 3) x
  have e : ξ + η - ⟪ξ + η, n⟫ • n = (ξ - ⟪ξ, n⟫ • n) + (η - ⟪η, n⟫ • n) := by
    rw [inner_add_left, add_smul]; abel
  have h1 : ‖(ξ - ⟪ξ, n⟫ • n) + (η - ⟪η, n⟫ • n)‖ ^ 2 ≤
      2 * ‖ξ - ⟪ξ, n⟫ • n‖ ^ 2 + 2 * ‖η - ⟪η, n⟫ • n‖ ^ 2 := by
    have := norm_add_le (ξ - ⟪ξ, n⟫ • n) (η - ⟪η, n⟫ • n)
    nlinarith [norm_nonneg ((ξ - ⟪ξ, n⟫ • n) + (η - ⟪η, n⟫ • n)),
      sq_nonneg (‖ξ - ⟪ξ, n⟫ • n‖ - ‖η - ⟪η, n⟫ • n‖)]
  have h2 : ⟪ξ + η, n⟫ ^ 2 ≤ 2 * ⟪ξ, n⟫ ^ 2 + 2 * ⟪η, n⟫ ^ 2 := by
    rw [inner_add_left]; nlinarith [sq_nonneg (⟪ξ, n⟫ - ⟪η, n⟫)]
  have hA := (bracket_rpow_pos x γ).le
  have hB := (bracket_rpow_pos x (γ + 2)).le
  rw [e]
  nlinarith [mul_le_mul_of_nonneg_left h1 hB, mul_le_mul_of_nonneg_left h2 hA]

/-- If `0 < c`, then `sigmaForm γ c u V (ξ + η)` is bounded above by `2 * sigmaForm γ c u V ξ + 2
* sigmaForm γ c u V η`. -/
theorem sigmaForm_add_le_loc {c : ℝ} (hc : 0 < c) (u V ξ η : Vel 3) :
    sigmaForm γ c u V (ξ + η) ≤ 2 * sigmaForm γ c u V ξ + 2 * sigmaForm γ c u V η := by
  simp only [sigmaForm_eq_ref c u V]
  have := sigmaForm_one_add_le (γ := γ) (ringV c u V) ξ η
  have hp : 0 < c ^ (γ + 5) := Real.rpow_pos_of_pos hc _
  nlinarith

/-- `Σ ⪰ c^{γ+5} ⟨V̊⟩^γ`. -/
theorem le_sigmaForm_loc (c : ℝ) (u V ξ : Vel 3) (hc : 0 < c) :
    c ^ (γ + 5) * (bracket (ringV c u V) ^ γ * ‖ξ‖ ^ 2) ≤ sigmaForm γ c u V ξ := by
  rw [sigmaForm_eq_ref, sigmaForm_one_zero]
  have h := norm_sq_eq_inner_unitDir_sq_add 0 (ringV c u V) ξ
  have h1 : bracket (ringV c u V) ^ γ ≤ bracket (ringV c u V) ^ (γ + 2) :=
    Real.rpow_le_rpow_of_exponent_le (one_le_bracket _) (by linarith)
  have hp : 0 < c ^ (γ + 5) := Real.rpow_pos_of_pos hc _
  refine mul_le_mul_of_nonneg_left ?_ hp.le
  rw [h]
  nlinarith [mul_le_mul_of_nonneg_right h1
    (sq_nonneg ‖ξ - ⟪ξ, unitDir 0 (ringV c u V)⟫ • unitDir 0 (ringV c u V)‖),
    bracket_rpow_pos (ringV c u V) γ]

/-- The radial direction: `Σ(V̊) = c^{γ+5} ⟨V̊⟩^γ |V̊|² ≤ c² Λ`. -/
theorem sigmaForm_ringV_le {c : ℝ} (hc : 0 < c) (u V : Vel 3) :
    sigmaForm γ c u V (ringV c u V) ≤ c ^ 2 * LamLoc γ c u V := by
  set x := ringV c u V
  have hrad : sigmaForm γ 1 0 x x = bracket x ^ γ * ‖x‖ ^ 2 := by
    rw [sigmaForm_one_zero]
    by_cases hx : x = 0
    · simp [hx]
    have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
    have hi : ⟪x, unitDir 0 x⟫ = ‖x‖ := by
      rw [unitDir, sub_zero, real_inner_smul_right, real_inner_self_eq_norm_sq]
      field_simp
    have hz : x - ⟪x, unitDir 0 x⟫ • unitDir 0 x = 0 := by
      rw [hi, unitDir, sub_zero, smul_smul, mul_inv_cancel₀ hn, one_smul, sub_self]
    rw [hz, hi]; simp
  rw [sigmaForm_eq_ref, hrad, LamLoc]
  have hx2 : ‖x‖ ^ 2 ≤ bracket x ^ (2 : ℝ) := by
    rw [Real.rpow_two, bracket_sq]; linarith
  have e1 : bracket x ^ γ * bracket x ^ (2 : ℝ) = bracket x ^ (γ + 2) :=
    (Real.rpow_add (bracket_pos x) γ 2).symm
  have e2 : c ^ (γ + 5) = c ^ 2 * c ^ (γ + 3) := by
    rw [show γ + 5 = (2 : ℝ) + (γ + 3) by ring, Real.rpow_add hc, Real.rpow_two]
  rw [e2, mul_assoc]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity)) (by positivity)
  calc bracket x ^ γ * ‖x‖ ^ 2 ≤ bracket x ^ γ * bracket x ^ (2 : ℝ) :=
        mul_le_mul_of_nonneg_left hx2 (bracket_rpow_pos x γ).le
    _ = _ := e1

/-- **Polarization** (Corollary 5.2, pointwise) for a symmetric bilinear `A` with
`|⟪A ξ, ξ⟫| ≤ K Σ(ξ)`: `|⟪A x, y⟫| ≤ 2K √Σ(x) √Σ(y)`. -/
theorem abs_inner_le_polar {A : Vel 3 → Vel 3} {S : Vel 3 → ℝ} {K : ℝ} (hK0 : 0 ≤ K)
    (hadd : ∀ a b, A (a + b) = A a + A b) (hsm : ∀ (t : ℝ) a, A (t • a) = t • A a)
    (hsym : ∀ a b, ⟪A a, b⟫ = ⟪A b, a⟫) (hS0 : ∀ a, 0 ≤ S a)
    (hSsm : ∀ (t : ℝ) a, S (t • a) = t ^ 2 * S a) (hSadd : ∀ a b, S (a + b) ≤ 2 * S a + 2 * S b)
    (hK : ∀ ξ, |⟪A ξ, ξ⟫| ≤ K * S ξ) (x y : Vel 3) :
    |⟪A x, y⟫| ≤ 2 * K * √(S x) * √(S y) := by
  have key : ∀ t > 0, |⟪A x, y⟫| ≤ t * (K * S x) + K * S y / t := by
    intro t ht
    have hs0 : 0 < √t := Real.sqrt_pos.2 ht
    have hst : √t * √t = t := Real.mul_self_sqrt ht.le
    have h4 : ∀ a b, 4 * ⟪A a, b⟫ =
        ⟪A (a + b), a + b⟫ - ⟪A (a + (-1 : ℝ) • b), a + (-1 : ℝ) • b⟫ := by
      intro a b
      rw [hadd, hadd, hsm]
      simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
      rw [hsym b a]
      ring
    have hB : ⟪A (√t • x), (√t)⁻¹ • y⟫ = ⟪A x, y⟫ := by
      rw [hsm, real_inner_smul_left, real_inner_smul_right, ← mul_assoc,
        mul_inv_cancel₀ hs0.ne', one_mul]
    have hS1 := hSadd (√t • x) ((√t)⁻¹ • y)
    have hS2 := hSadd (√t • x) ((-1 : ℝ) • (√t)⁻¹ • y)
    rw [hSsm (-1 : ℝ), neg_one_sq, one_mul] at hS2
    have hx' : S (√t • x) = t * S x := by rw [hSsm, sq, hst]
    have hy' : S ((√t)⁻¹ • y) = S y / t := by rw [hSsm, inv_pow, sq, hst, inv_mul_eq_div]
    rw [hx', hy'] at hS1 hS2
    have e1 := hK (√t • x + (√t)⁻¹ • y)
    have e2 := hK (√t • x + (-1 : ℝ) • (√t)⁻¹ • y)
    have hm1 := mul_le_mul_of_nonneg_left hS1 hK0
    have hm2 := mul_le_mul_of_nonneg_left hS2 hK0
    have h44 := h4 (√t • x) ((√t)⁻¹ • y)
    rw [hB] at h44
    have : |4 * ⟪A x, y⟫| ≤ K * (4 * (t * S x + S y / t)) := by
      rw [h44]
      refine (abs_sub _ _).trans ?_
      linarith
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)] at this
    have e : K * (4 * (t * S x + S y / t)) = 4 * (t * (K * S x) + K * S y / t) := by ring
    linarith
  have h := le_two_sqrt_mul_sqrt (mul_nonneg hK0 (hS0 x)) (mul_nonneg hK0 (hS0 y)) key
  rw [Real.sqrt_mul hK0, Real.sqrt_mul hK0] at h
  calc |⟪A x, y⟫| ≤ 2 * (√K * √(S x)) * (√K * √(S y)) := h
    _ = 2 * (√K * √K) * √(S x) * √(S y) := by ring
    _ = _ := by rw [Real.mul_self_sqrt hK0]

/-! ### Rapid decay (auxiliary) -/

/-- `a` decays faster than any power of `1 + |V|`. -/
def RapidDecay (a : Vel 3 → ℝ) : Prop := ∀ q : ℝ, ∃ C, ∀ V, |a V| ≤ C * (1 + ‖V‖) ^ (-q)

/-- Assume `a` decays faster than every inverse power of the velocity norm and `∀ V, |b V| ≤ K *
(1 + ‖V‖) ^ p * |a V|`. Then `b` decays faster than every inverse power of the velocity norm. -/
theorem RapidDecay.of_le {a b : Vel 3 → ℝ} (ha : RapidDecay a) {K p : ℝ}
    (h : ∀ V, |b V| ≤ K * (1 + ‖V‖) ^ p * |a V|) : RapidDecay b := by
  intro q
  obtain ⟨C, hC⟩ := ha (q + p)
  refine ⟨|K| * C, fun V => ?_⟩
  have hW : 0 < 1 + ‖V‖ := by positivity
  have hp : 0 < (1 + ‖V‖) ^ p := Real.rpow_pos_of_pos hW p
  have e : (1 + ‖V‖) ^ p * (1 + ‖V‖) ^ (-(q + p)) = (1 + ‖V‖) ^ (-q) := by
    rw [← Real.rpow_add hW]; ring_nf
  calc |b V| ≤ K * (1 + ‖V‖) ^ p * |a V| := h V
    _ ≤ |K| * (1 + ‖V‖) ^ p * (C * (1 + ‖V‖) ^ (-(q + p))) := by
        gcongr
        · exact le_abs_self K
        · exact hC V
    _ = |K| * C * (1 + ‖V‖) ^ (-q) := by rw [← e]; ring

/-- Assume `a` decays faster than every inverse power of the velocity norm and `b` decays faster
than every inverse power of the velocity norm. Then the map `fun V => a V + b V` decays faster
than every inverse power of the velocity norm. -/
theorem RapidDecay.add {a b : Vel 3 → ℝ} (ha : RapidDecay a) (hb : RapidDecay b) :
    RapidDecay fun V => a V + b V := by
  intro q
  obtain ⟨C₁, h₁⟩ := ha q
  obtain ⟨C₂, h₂⟩ := hb q
  exact ⟨C₁ + C₂, fun V => (abs_add_le _ _).trans (by linarith [h₁ V, h₂ V])⟩

/-- If `a` decays faster than every inverse power of the velocity norm and `∀ V, |b V| ≤ K`, then
the map `fun V => b V * a V` decays faster than every inverse power of the velocity norm. -/
theorem RapidDecay.mul_bdd {a b : Vel 3 → ℝ} (ha : RapidDecay a) {K : ℝ} (hb : ∀ V, |b V| ≤ K) :
    RapidDecay fun V => b V * a V :=
  ha.of_le (K := K) (p := 0) fun V => by
    rw [Real.rpow_zero, mul_one, abs_mul]
    exact mul_le_mul_of_nonneg_right (hb V) (abs_nonneg _)

/-- If `a` decays faster than every inverse power of the velocity norm, then there exists `K` such
that for every `V`, the absolute value of `a V` is bounded above by `K`. -/
theorem RapidDecay.bdd {a : Vel 3 → ℝ} (ha : RapidDecay a) : ∃ K, ∀ V, |a V| ≤ K := by
  obtain ⟨C, hC⟩ := ha 0
  exact ⟨C, fun V => by simpa using hC V⟩

/-- Assume `a` decays faster than every inverse power of the velocity norm and `b` decays faster
than every inverse power of the velocity norm. Then the map `fun V => a V * b V` decays faster
than every inverse power of the velocity norm. -/
theorem RapidDecay.mul {a b : Vel 3 → ℝ} (ha : RapidDecay a) (hb : RapidDecay b) :
    RapidDecay fun V => a V * b V := by
  obtain ⟨K, hK⟩ := ha.bdd
  exact hb.mul_bdd hK

/-- Assume `a` decays faster than every inverse power of the velocity norm and `a` is almost
everywhere strongly measurable. Then `a` is integrable. -/
theorem RapidDecay.integrable {a : Vel 3 → ℝ} (ha : RapidDecay a)
    (hm : AEStronglyMeasurable a) : Integrable a := by
  obtain ⟨C, hC⟩ := ha 4
  exact integrable_of_decay hm (C := C) fun V => by simpa [Real.norm_eq_abs] using hC V

/-- If `f` is a Schwartz function, then `f` decays faster than every inverse power of the velocity
norm. -/
theorem rapidDecay_of_schwartz {f : Vel 3 → ℝ} (hf : IsSchwartzFn f) : RapidDecay f := by
  intro q
  obtain ⟨C, -, hC⟩ := schwartzFn_decay hf q
  exact ⟨C, hC⟩

/-- If `f` is a Schwartz function, then the map `fun V => ‖gradient f V‖` decays faster than every
inverse power of the velocity norm. -/
theorem rapidDecay_gradient {f : Vel 3 → ℝ} (hf : IsSchwartzFn f) :
    RapidDecay fun V => ‖gradient f V‖ := by
  intro q
  obtain ⟨C, -, hC⟩ := schwartzFn_decay_gradient hf q
  exact ⟨C, fun V => by simpa using hC V⟩

/-- If `f` is a Schwartz function, then the map `fun V => ‖fderiv ℝ (gradient f) V‖` decays faster
than every inverse power of the velocity norm. -/
theorem rapidDecay_fderiv_gradient {f : Vel 3 → ℝ} (hf : IsSchwartzFn f) :
    RapidDecay fun V => ‖fderiv ℝ (gradient f) V‖ := by
  obtain ⟨φ, rfl⟩ := hf
  intro q
  obtain ⟨C, -, hC⟩ := schwartz_decay
    (SchwartzMap.fderivCLM ℝ (Vel 3) _ (SchwartzMap.fderivCLM ℝ (Vel 3) ℝ φ)) q
  refine ⟨C, fun V => ?_⟩
  have e : gradient (⇑φ) = fun x => (InnerProductSpace.toDual ℝ (Vel 3)).symm (fderiv ℝ φ x) :=
    rfl
  set L : (Vel 3 →L[ℝ] ℝ) →L[ℝ] Vel 3 :=
    (InnerProductSpace.toDual ℝ (Vel 3)).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hg : DifferentiableAt ℝ (fderiv ℝ φ) V :=
    (SchwartzMap.fderivCLM ℝ (Vel 3) ℝ φ).differentiableAt
  have hD : HasFDerivAt (gradient ⇑φ) (L.comp (fderiv ℝ (fderiv ℝ φ) V)) V := by
    rw [e]; exact L.hasFDerivAt.comp V hg.hasFDerivAt
  have hL : ‖L.comp (fderiv ℝ (fderiv ℝ φ) V)‖ ≤ ‖fderiv ℝ (fderiv ℝ φ) V‖ :=
    ContinuousLinearMap.opNorm_le_bound _ (ContinuousLinearMap.opNorm_nonneg _) fun v => by
      simp only [L, ContinuousLinearMap.comp_apply]
      simpa using (fderiv ℝ (fderiv ℝ φ) V).le_opNorm v
  simp only [abs_norm]
  rw [hD.fderiv]
  have h2 := hC V
  simp only [SchwartzMap.fderivCLM_apply] at h2
  exact hL.trans h2


/-- `|∇ · Y| ≤ 3 |DY|`. -/
theorem abs_divergence_le {Y : Vel 3 → Vel 3} {V : Vel 3} (hY : DifferentiableAt ℝ Y V) :
    |divergence Y V| ≤ 3 * ‖fderiv ℝ Y V‖ := by
  rw [divergence_eq_sum hY]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have h : ∀ j : Fin 3, |fderiv ℝ (fun x => ⟪𝔟 j, Y x⟫) V (𝔟 j)| ≤ ‖fderiv ℝ Y V‖ := by
    intro j
    have hD : HasFDerivAt (fun x => ⟪𝔟 j, Y x⟫) ((innerSL ℝ (𝔟 j)).comp (fderiv ℝ Y V)) V :=
      (innerSL ℝ (𝔟 j)).hasFDerivAt.comp V hY.hasFDerivAt
    rw [hD.fderiv, ContinuousLinearMap.comp_apply, innerSL_apply_apply]
    refine (abs_inner_basis_le j _).trans ?_
    simpa [(𝔟).orthonormal.1 j] using (fderiv ℝ Y V).le_opNorm (𝔟 j)
  calc ∑ j, |fderiv ℝ (fun x => ⟪𝔟 j, Y x⟫) V (𝔟 j)| ≤ ∑ _j : Fin 3, ‖fderiv ℝ Y V‖ :=
        Finset.sum_le_sum fun j _ => h j
    _ = 3 * ‖fderiv ℝ Y V‖ := by simp

/-- Derivative of `V ↦ B(V) X(V)` for `B(V)` linear (given by its values on the basis). -/
theorem norm_fderiv_field_le {B : Vel 3 → Vel 3 → Vel 3}
    (hlin : ∀ V ξ, B V ξ = ∑ k, ⟪𝔟 k, ξ⟫ • B V (𝔟 k)) {X : Vel 3 → Vel 3} {V : Vel 3}
    (hX : DifferentiableAt ℝ X V) (hB : ∀ k, DifferentiableAt ℝ (fun V' => B V' (𝔟 k)) V)
    {Ka Kd : ℝ} (hKa : ∀ k, ‖B V (𝔟 k)‖ ≤ Ka)
    (hKd : ∀ k, ‖fderiv ℝ (fun V' => B V' (𝔟 k)) V‖ ≤ Kd) :
    DifferentiableAt ℝ (fun V' => B V' (X V')) V ∧
      ‖fderiv ℝ (fun V' => B V' (X V')) V‖ ≤ 3 * (‖fderiv ℝ X V‖ * Ka + ‖X V‖ * Kd) := by
  have e : (fun V' => B V' (X V')) = fun V' => ∑ k, ⟪𝔟 k, X V'⟫ • B V' (𝔟 k) :=
    funext fun V' => hlin V' (X V')
  have hk : ∀ k ∈ (Finset.univ : Finset (Fin 3)),
      HasFDerivAt (fun V' => ⟪𝔟 k, X V'⟫ • B V' (𝔟 k))
        (⟪𝔟 k, X V⟫ • fderiv ℝ (fun V' => B V' (𝔟 k)) V +
          ((innerSL ℝ (𝔟 k)).comp (fderiv ℝ X V)).smulRight (B V (𝔟 k))) V := fun k _ =>
    ((innerSL ℝ (𝔟 k)).hasFDerivAt.comp V hX.hasFDerivAt).smul (hB k).hasFDerivAt
  have hS := HasFDerivAt.fun_sum hk
  rw [e]
  refine ⟨hS.differentiableAt, ?_⟩
  rw [hS.fderiv]
  refine (norm_sum_le _ _).trans ?_
  have hX0 := norm_nonneg (X V)
  have h1 : ∀ k : Fin 3, ‖⟪𝔟 k, X V⟫ • fderiv ℝ (fun V' => B V' (𝔟 k)) V +
      ((innerSL ℝ (𝔟 k)).comp (fderiv ℝ X V)).smulRight (B V (𝔟 k))‖ ≤
      ‖fderiv ℝ X V‖ * Ka + ‖X V‖ * Kd := by
    intro k
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, ContinuousLinearMap.norm_smulRight_apply, Real.norm_eq_abs]
    have hi : ‖(innerSL ℝ (𝔟 k)).comp (fderiv ℝ X V)‖ ≤ ‖fderiv ℝ X V‖ := by
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
      rw [innerSL_apply_norm, (𝔟).orthonormal.1 k, one_mul]
    have := abs_inner_basis_le k (X V)
    have hKd0 : 0 ≤ Kd := (norm_nonneg _).trans (hKd k)
    have hKa0 : 0 ≤ Ka := (norm_nonneg _).trans (hKa k)
    nlinarith [mul_le_mul this (hKd k) (norm_nonneg _) hX0,
      mul_le_mul hi (hKa k) (norm_nonneg _) (norm_nonneg _)]
  calc ∑ k, ‖⟪𝔟 k, X V⟫ • fderiv ℝ (fun V' => B V' (𝔟 k)) V +
        ((innerSL ℝ (𝔟 k)).comp (fderiv ℝ X V)).smulRight (B V (𝔟 k))‖
      ≤ ∑ _k : Fin 3, (‖fderiv ℝ X V‖ * Ka + ‖X V‖ * Kd) := Finset.sum_le_sum fun k _ => h1 k
    _ = _ := by simp; ring

/-! ### Local coefficient bounds -/

/-- Regularity package for `F = M₁^{1/2} f`. -/
theorem sqrtM1_regular {c : ℝ} (hc : 0 < c) (u : Vel 3) {f : Vel 3 → ℝ} (hf : IsSchwartzFn f) :
    AEStronglyMeasurable (fun W => √(M1loc c u W) * f W) ∧
    Integrable (fun w => (1 + ‖w‖) ^ (γ + 2) * (√(M1loc c u w) * f w)) ∧
    Integrable (fun w => (1 + ‖w - 0‖) ^ (γ + 2) * (√(M1loc c u w) * f w)) := by
  have hF := isSchwartzFn_sqrtM1loc_mul hc u hf
  have h := (schwartzFn_integrable_weight hF (γ + 2)).1
  exact ⟨(schwartzFn_contDiff hF (n := 0)).continuous.aestronglyMeasurable, h,
    by simpa only [sub_zero] using h⟩

/-- **Corollary 5.2** (pointwise): `|⟪A x, y⟫| ≤ K c^{−3} wL2 √Σ(x) √Σ(y)`. -/
theorem abs_inner_Aloc_le (hγ : 0 ≤ γ) (N : ℝ) (hN : 0 ≤ N) : ∃ K : ℝ, 0 ≤ K ∧ ∀ c, 0 < c →
    ∀ (u : Vel 3) (f : Vel 3 → ℝ), IsSchwartzFn f → ∀ V x y : Vel 3,
      |⟪Aloc γ c u f V x, y⟫| ≤
        K * c⁻¹ ^ 3 * wL2 N c u f * √(sigmaForm γ c u V x) * √(sigmaForm γ c u V y) := by
  obtain ⟨C, hC⟩ := diffMatrix_sqrtM1_le hγ N hN
  refine ⟨2 * max C 0, by positivity, fun c hc u f hf V x y => ?_⟩
  obtain ⟨hFm, hFi, hFi0⟩ := sqrtM1_regular (γ := γ) hc u hf
  have hK0 : 0 ≤ max C 0 * c⁻¹ ^ 3 * wL2 N c u f := by
    have := wL2_nonneg N c u f; positivity
  have h := abs_inner_le_polar (A := Aloc γ c u f V) (S := sigmaForm γ c u V) hK0
    (diffMatrix_add_right (by linarith) hFm hFi V) (fun t a => diffMatrix_smul_right γ _ V t a)
    (fun a b => by
      rw [Aloc, Aloc, inner_diffMatrix_comm (by linarith) hFm hFi0, real_inner_comm])
    (fun a => sigmaForm_nonneg_loc c hc.le u V a) (fun t a => sigmaForm_smul_right c u V t a)
    (fun a b => sigmaForm_add_le_loc hc u V a b) (fun ξ => (hC c hc u f hf V ξ).trans (by
      have := sigmaForm_nonneg_loc (γ := γ) c hc.le u V ξ
      have := wL2_nonneg N c u f
      gcongr; exact le_max_left _ _)) x y
  calc _ ≤ _ := h
    _ = _ := by ring

/-- Bound on the drift: `|b[M₁^{1/2} f](V)| ≤ K wL2 c^{γ+1} ⟨V̊⟩^{γ+1}`. -/
theorem norm_bloc_le (hγ : 0 ≤ γ) (N : ℝ) (hN : 0 ≤ N) : ∃ K : ℝ, 0 ≤ K ∧ ∀ c, 0 < c →
    ∀ (u : Vel 3) (f : Vel 3 → ℝ), IsSchwartzFn f → ∀ V : Vel 3,
      ‖bloc γ c u f V‖ ≤ K * wL2 N c u f * c ^ (γ + 1) * bracket (ringV c u V) ^ (γ + 1) := by
  refine ⟨2 * momB (γ + 1) N * √2 ^ (γ + 1), by have := momB_nonneg (γ + 1) N; positivity,
    fun c hc u f hf V => ?_⟩
  obtain ⟨hi1, hm1⟩ := ref_moment_le hc u hf hN (k := γ + 1) (by linarith)
  have hb := norm_drift_le (γ := γ) (a := 0) (by linarith) hi1 (ringV c u V)
  rw [bloc, drift_eq_ref hc u, sqrt_M1loc_mul_ref hc, drift_const_mul, smul_smul, norm_smul,
    Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hJ := one_add_norm_rpow_le (by linarith : 0 ≤ γ + 1) (ringV c u V)
  have hB := momB_nonneg (γ + 1) N
  have hL := wL2_nonneg N c u f
  have hj := (bracket_rpow_pos (ringV c u V) (γ + 1)).le
  have h3 : |((3 : ℕ) : ℝ) - 1| = 2 := by norm_num
  rw [h3] at hb
  calc c ^ (γ + 4) * √((c ^ 3)⁻¹) * ‖drift γ (fun x => √(mu x) * f (u + c • x)) (ringV c u V)‖
      ≤ c ^ (γ + 4) * √((c ^ 3)⁻¹) * (2 * (√2 ^ (γ + 1) * bracket (ringV c u V) ^ (γ + 1)) *
          (momB (γ + 1) N * √((c ^ 3)⁻¹) * wL2 N c u f)) := by
        refine mul_le_mul_of_nonneg_left (hb.trans ?_) (by positivity)
        exact mul_le_mul (mul_le_mul_of_nonneg_left hJ (by norm_num)) hm1
          (integral_nonneg fun _ => by positivity) (by positivity)
    _ = 2 * momB (γ + 1) N * √2 ^ (γ + 1) * wL2 N c u f *
          (c ^ (γ + 1 + 3) * (√((c ^ 3)⁻¹) * √((c ^ 3)⁻¹))) * bracket (ringV c u V) ^ (γ + 1) := by
        rw [show γ + 1 + 3 = γ + 4 by ring]; ring
    _ = _ := by rw [sqrt_inv_pow_three_sq hc, inv_pow, rpow_add_five_mul_inv hc]

/-- The norm of `𝔟 k` is bounded above by `1`. -/
theorem norm_basis (k : Fin 3) : ‖𝔟 k‖ ≤ 1 := le_of_eq ((𝔟).orthonormal.1 k)

/-- If `0 < c`, then the norm of `fderiv ℝ (ringV c u) V` is bounded above by `c⁻¹`. -/
theorem norm_fderiv_ringV_le {c : ℝ} (hc : 0 < c) (u V : Vel 3) :
    ‖fderiv ℝ (ringV c u) V‖ ≤ c⁻¹ := by
  rw [(hasFDerivAt_ringV c u V).fderiv]
  refine (norm_smul_le c⁻¹ (ContinuousLinearMap.id ℝ (Vel 3))).trans ?_
  rw [Real.norm_eq_abs, abs_of_pos (inv_pos.2 hc)]
  exact mul_le_of_le_one_right (inv_pos.2 hc).le ContinuousLinearMap.norm_id_le

/-- `|∇ · (A V̊)| ≲ wL2 c^{γ+1} ⟨V̊⟩^{γ+2}` (from (5.3) with `i = 0, 1`). -/
theorem abs_divergence_Aloc_ringV_le (hγ : 0 ≤ γ) (N : ℝ) (hN : 0 ≤ N) : ∃ K : ℝ, 0 ≤ K ∧
    ∀ c, 0 < c → ∀ (u : Vel 3) (f : Vel 3 → ℝ), IsSchwartzFn f → ∀ V : Vel 3,
      DifferentiableAt ℝ (fun V' => Aloc γ c u f V' (ringV c u V')) V ∧
      |divergence (fun V' => Aloc γ c u f V' (ringV c u V')) V| ≤
        K * wL2 N c u f * c ^ (γ + 1) * bracket (ringV c u V) ^ (γ + 2) := by
  obtain ⟨C0, hC0⟩ := deriv_diffMatrix_sqrtM1_le_01 hγ N hN 0 (by norm_num)
  obtain ⟨C1, hC1⟩ := deriv_diffMatrix_sqrtM1_le_01 hγ N hN 1 le_rfl
  refine ⟨9 * (max C0 0 + max C1 0), by positivity, fun c hc u f hf V => ?_⟩
  obtain ⟨hFm, hFi, -⟩ := sqrtM1_regular (γ := γ) hc u hf
  have hγ' : -1 < γ := by linarith
  set x := ringV c u V
  set W := wL2 N c u f
  have hW := wL2_nonneg N c u f
  have hj1 := (bracket_rpow_pos x (γ + 1)).le
  have hj2 := (bracket_rpow_pos x (γ + 2)).le
  have hcp1 : 0 < c ^ (γ + 1) := Real.rpow_pos_of_pos hc _
  set M0 := max C0 0
  set M1 := max C1 0
  have hM0 : 0 ≤ M0 := le_max_right _ _
  have hM1 : 0 ≤ M1 := le_max_right _ _
  have hKa : ∀ k, ‖Aloc γ c u f V (𝔟 k)‖ ≤ M0 * W * c ^ (γ + 2) * bracket x ^ (γ + 2) := by
    intro k
    have h := hC0 c hc u f hf V (𝔟 k) (norm_basis k)
    simp only [norm_iteratedFDeriv_zero, Nat.cast_zero, sub_zero] at h
    refine h.trans ?_
    gcongr; exact le_max_left _ _
  have hKd : ∀ k, ‖fderiv ℝ (fun V' => Aloc γ c u f V' (𝔟 k)) V‖ ≤
      M1 * W * c ^ (γ + 1) * bracket x ^ (γ + 1) := by
    intro k
    have h := hC1 c hc u f hf V (𝔟 k) (norm_basis k)
    rw [norm_iteratedFDeriv_one, show γ + 2 - ((1 : ℕ) : ℝ) = γ + 1 by push_cast; ring] at h
    refine h.trans ?_
    gcongr; exact le_max_left _ _
  obtain ⟨hd, hD⟩ := norm_fderiv_field_le (B := Aloc γ c u f)
    (fun V ξ => diffMatrix_eq_sum_basis hγ' hFm hFi V ξ)
    ((contDiff_ringV c u).differentiable one_ne_zero V)
    (fun k => (contDiff_diffMatrix hγ' hFm hFi _).differentiable one_ne_zero V) hKa hKd
  refine ⟨hd, (abs_divergence_le hd).trans ?_⟩
  have hr := norm_fderiv_ringV_le hc u V
  have hx := norm_le_bracket x
  have e1 : c⁻¹ * c ^ (γ + 2) = c ^ (γ + 1) := by
    rw [show γ + 2 = (γ + 1) + 1 by ring, Real.rpow_add_one hc.ne' (γ + 1)]; field_simp
  have e2 : bracket x * bracket x ^ (γ + 1) = bracket x ^ (γ + 2) := by
    rw [show γ + 2 = (γ + 1) + 1 by ring, Real.rpow_add_one (bracket_pos x).ne' (γ + 1), mul_comm]
  have hKa0 : 0 ≤ M0 * W * c ^ (γ + 2) * bracket x ^ (γ + 2) := by positivity
  have hKd0 : 0 ≤ M1 * W * c ^ (γ + 1) * bracket x ^ (γ + 1) := by positivity
  calc 3 * ‖fderiv ℝ (fun V' => Aloc γ c u f V' (ringV c u V')) V‖
      ≤ 3 * (3 * (c⁻¹ * (M0 * W * c ^ (γ + 2) * bracket x ^ (γ + 2)) +
          bracket x * (M1 * W * c ^ (γ + 1) * bracket x ^ (γ + 1)))) := by
        refine mul_le_mul_of_nonneg_left (hD.trans ?_) (by norm_num)
        refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by norm_num)
        · exact mul_le_mul_of_nonneg_right hr hKa0
        · exact mul_le_mul_of_nonneg_right hx hKd0
    _ = 9 * (M0 * W * (c⁻¹ * c ^ (γ + 2)) * bracket x ^ (γ + 2) +
          M1 * W * c ^ (γ + 1) * (bracket x * bracket x ^ (γ + 1))) := by ring
    _ = _ := by rw [e1, e2]; ring

/-! ### Polynomial bounds and integration by parts against Schwartz functions -/

/-- `|Φ V| ≤ K (1 + |V|)^p`. -/
def PolyBd (Φ : Vel 3 → ℝ) : Prop := ∃ K p : ℝ, 0 ≤ p ∧ ∀ V, |Φ V| ≤ K * (1 + ‖V‖) ^ p

/-- If `Φ` has at most polynomial growth in velocity and `∀ V, |Ψ V| ≤ |Φ V|`, then `Ψ` has at
most polynomial growth in velocity. -/
theorem PolyBd.of_le {Φ Ψ : Vel 3 → ℝ} (hΦ : PolyBd Φ) (h : ∀ V, |Ψ V| ≤ |Φ V|) : PolyBd Ψ := by
  obtain ⟨K, p, hp, hK⟩ := hΦ
  exact ⟨K, p, hp, fun V => (h V).trans (hK V)⟩

/-- The map `fun _ => a` has at most polynomial growth in velocity. -/
theorem PolyBd.const (a : ℝ) : PolyBd fun _ => a :=
  ⟨|a|, 0, le_rfl, fun V => by simp⟩

/-- If `Φ` has at most polynomial growth in velocity and `Ψ` has at most polynomial growth in
velocity, then the map `fun V => Φ V + Ψ V` has at most polynomial growth in velocity. -/
theorem PolyBd.add {Φ Ψ : Vel 3 → ℝ} (hΦ : PolyBd Φ) (hΨ : PolyBd Ψ) :
    PolyBd fun V => Φ V + Ψ V := by
  obtain ⟨K₁, p₁, hp₁, h₁⟩ := hΦ
  obtain ⟨K₂, p₂, hp₂, h₂⟩ := hΨ
  refine ⟨|K₁| + |K₂|, p₁ + p₂, by linarith, fun V => ?_⟩
  have hW : 1 ≤ 1 + ‖V‖ := by linarith [norm_nonneg V]
  have e1 : (1 + ‖V‖) ^ p₁ ≤ (1 + ‖V‖) ^ (p₁ + p₂) :=
    Real.rpow_le_rpow_of_exponent_le hW (by linarith)
  have e2 : (1 + ‖V‖) ^ p₂ ≤ (1 + ‖V‖) ^ (p₁ + p₂) :=
    Real.rpow_le_rpow_of_exponent_le hW (by linarith)
  have f1 : K₁ * (1 + ‖V‖) ^ p₁ ≤ |K₁| * (1 + ‖V‖) ^ (p₁ + p₂) :=
    mul_le_mul (le_abs_self _) e1 (by positivity) (abs_nonneg _)
  have f2 : K₂ * (1 + ‖V‖) ^ p₂ ≤ |K₂| * (1 + ‖V‖) ^ (p₁ + p₂) :=
    mul_le_mul (le_abs_self _) e2 (by positivity) (abs_nonneg _)
  calc |Φ V + Ψ V| ≤ |Φ V| + |Ψ V| := abs_add_le _ _
    _ ≤ _ := by linarith [h₁ V, h₂ V]

/-- If `Φ` has at most polynomial growth in velocity and `Ψ` has at most polynomial growth in
velocity, then the map `fun V => Φ V * Ψ V` has at most polynomial growth in velocity. -/
theorem PolyBd.mul {Φ Ψ : Vel 3 → ℝ} (hΦ : PolyBd Φ) (hΨ : PolyBd Ψ) :
    PolyBd fun V => Φ V * Ψ V := by
  obtain ⟨K₁, p₁, hp₁, h₁⟩ := hΦ
  obtain ⟨K₂, p₂, hp₂, h₂⟩ := hΨ
  refine ⟨K₁ * K₂, p₁ + p₂, by linarith, fun V => ?_⟩
  have hW : 0 < 1 + ‖V‖ := by positivity
  rw [abs_mul, Real.rpow_add hW]
  have := h₁ V; have := h₂ V
  calc |Φ V| * |Ψ V| ≤ (K₁ * (1 + ‖V‖) ^ p₁) * (K₂ * (1 + ‖V‖) ^ p₂) :=
        mul_le_mul (h₁ V) (h₂ V) (abs_nonneg _) ((abs_nonneg _).trans (h₁ V))
    _ = _ := by ring

/-- Assume `a` decays faster than every inverse power of the velocity norm and `b` has at most
polynomial growth in velocity. Then the map `fun V => b V * a V` decays faster than every inverse
power of the velocity norm. -/
theorem RapidDecay.poly_mul {a b : Vel 3 → ℝ} (ha : RapidDecay a) (hb : PolyBd b) :
    RapidDecay fun V => b V * a V := by
  obtain ⟨K, p, -, hK⟩ := hb
  exact ha.of_le (K := K) (p := p) fun V => by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hK V) (abs_nonneg _)

/-- If `a` decays faster than every inverse power of the velocity norm, then the map `fun V => |a
V|` decays faster than every inverse power of the velocity norm. -/
theorem RapidDecay.abs {a : Vel 3 → ℝ} (ha : RapidDecay a) : RapidDecay fun V => |a V| :=
  fun q => by obtain ⟨C, hC⟩ := ha q; exact ⟨C, fun V => by simpa using hC V⟩

/-- Integration by parts against a Schwartz function for polynomially bounded `C¹` fields. -/
theorem integral_divergence_mul_schwartz {F : Vel 3 → Vel 3} {φ : Vel 3 → ℝ}
    (hF : ContDiff ℝ 1 F) (hφ : IsSchwartzFn φ) (hF0 : PolyBd fun V => ‖F V‖)
    (hF1 : PolyBd fun V => ‖fderiv ℝ F V‖) :
    ∫ V, divergence F V * φ V = -∫ V, ⟪F V, gradient φ V⟫ := by
  have hφC : ContDiff ℝ 1 φ := schwartzFn_contDiff hφ
  have hφr := (rapidDecay_of_schwartz hφ).abs
  have hgr := rapidDecay_gradient hφ
  have hFc := hF.continuous
  have hDc := hF.continuous_fderiv one_ne_zero
  refine integral_divergence_mul_of_integrable hF hφC ?_ ?_ ?_
  · exact (hφr.poly_mul hF1).integrable (hDc.norm.mul hφC.continuous.abs).aestronglyMeasurable
  · have := (hgr.poly_mul hF0).integrable
      (hFc.norm.mul (schwartzFn_continuous_gradient hφ).norm).aestronglyMeasurable
    simpa only [norm_gradient_eq] using this
  · exact (hφr.poly_mul hF0).integrable (hFc.norm.mul hφC.continuous.abs).aestronglyMeasurable

/-- If `F` is a Schwartz function, then `fun w => (1 + ‖w‖) ^ k * fderiv ℝ F w e` is integrable.
-/
theorem integrable_weight_fderiv_apply {F : Vel 3 → ℝ} (hF : IsSchwartzFn F) (k : ℝ)
    (e : Vel 3) : Integrable fun w => (1 + ‖w‖) ^ k * fderiv ℝ F w e := by
  have hgi := (schwartzFn_integrable_weight hF k).2
  refine (hgi.mul_const ‖e‖).mono'
    (((continuous_const.add continuous_norm).rpow_const fun x =>
      Or.inl (add_pos_of_pos_of_nonneg one_pos (norm_nonneg x)).ne').aestronglyMeasurable.mul
      (measurable_fderiv_apply_const ℝ F e).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun w => ?_)
  have hW : 0 ≤ (1 + ‖w‖) ^ k := by positivity
  rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg hW, Real.norm_eq_abs, mul_assoc]
  gcongr
  rw [← inner_gradient_left]
  exact abs_real_inner_le_norm _ _

/-- Qualitative polynomial bounds on `A[F]`, `∇A[F]`, `b[F]`, `∇b[F]` for Schwartz `F`. -/
theorem coeff_poly (hγ : 0 ≤ γ) {F : Vel 3 → ℝ} (hF : IsSchwartzFn F) : ∃ K : ℝ, 0 ≤ K ∧ ∀ V,
    (∀ k, ‖diffMatrix γ F V (𝔟 k)‖ ≤ K * (1 + ‖V‖) ^ (γ + 2)) ∧
    (∀ k, ‖fderiv ℝ (fun V' => diffMatrix γ F V' (𝔟 k)) V‖ ≤ K * (1 + ‖V‖) ^ (γ + 2)) ∧
    ‖drift γ F V‖ ≤ K * (1 + ‖V‖) ^ (γ + 2) ∧
    ‖fderiv ℝ (drift γ F) V‖ ≤ K * (1 + ‖V‖) ^ (γ + 2) := by
  have hγ' : -1 < γ := by linarith
  have hFC : ContDiff ℝ 1 F := schwartzFn_contDiff hF
  have hFm : AEStronglyMeasurable F := hFC.continuous.aestronglyMeasurable
  obtain ⟨hFi, hFg⟩ := schwartzFn_integrable_weight hF (γ + 2)
  have hFi0 : Integrable fun w => (1 + ‖w - 0‖) ^ (γ + 2) * F w := by simpa using hFi
  have hFi1 : Integrable fun w => (1 + ‖w - 0‖) ^ (γ + 1) * F w := by
    simpa using (schwartzFn_integrable_weight hF (γ + 1)).1
  set m0 := ∫ w, (1 + ‖w - 0‖) ^ (γ + 2) * |F w|
  set m1 := ∫ w, (1 + ‖w - 0‖) ^ (γ + 1) * |F w|
  set Kk := |γ + 2| + |γ| + 2
  -- derivatives of `F` along the basis
  set Fj : Fin 3 → Vel 3 → ℝ := fun j w => fderiv ℝ F w (𝔟 j)
  have hFjm : ∀ j, AEStronglyMeasurable (Fj j) := fun j =>
    (measurable_fderiv_apply_const ℝ F _).aestronglyMeasurable
  have hFji : ∀ j, Integrable fun w => (1 + ‖w‖) ^ (γ + 2) * Fj j w := fun j =>
    integrable_weight_fderiv_apply hF _ _
  have hFji1 : ∀ j, Integrable fun w => (1 + ‖w - 0‖) ^ (γ + 1) * Fj j w := fun j => by
    simp only [sub_zero]; exact integrable_weight_fderiv_apply hF (γ + 1) (𝔟 j)
  set mj := ∑ j, ∫ w, (1 + ‖w - 0‖) ^ (γ + 1) * |Fj j w|
  have hm0 : 0 ≤ m0 := integral_nonneg fun w => by positivity
  have hm1 : 0 ≤ m1 := integral_nonneg fun w => by positivity
  have hmj : 0 ≤ mj := Finset.sum_nonneg fun j _ => integral_nonneg fun w => by positivity
  have hKk : 0 ≤ Kk := by positivity
  have hb_eq : drift γ F = fun V => ∑ j, diffMatrix γ (Fj j) V (𝔟 j) :=
    funext fun V => drift_eq_sum hγ' (hFC.differentiable one_ne_zero) hFi hFg V
  refine ⟨2 * m0 + Kk * m1 + 2 * m1 + Kk * mj, by positivity, fun V => ?_⟩
  have hW1 : (1 : ℝ) ≤ 1 + ‖V‖ := by linarith [norm_nonneg V]
  have hp1 : (1 + ‖V‖) ^ (γ + 1) ≤ (1 + ‖V‖) ^ (γ + 2) :=
    Real.rpow_le_rpow_of_exponent_le hW1 (by linarith)
  have hp2 : 0 ≤ (1 + ‖V‖) ^ (γ + 2) := by positivity
  have hp1' : 0 ≤ (1 + ‖V‖) ^ (γ + 1) := by positivity
  have hK : 2 * m0 ≤ 2 * m0 + Kk * m1 + 2 * m1 + Kk * mj := by
    have : 0 ≤ Kk * m1 := by positivity
    have : 0 ≤ Kk * mj := by positivity
    linarith
  refine ⟨fun k => ?_, fun k => ?_, ?_, ?_⟩
  · have h := norm_diffMatrix_le (γ := γ) (a := 0) (by linarith) hFi0 V (𝔟 k)
    rw [sub_zero, (𝔟).orthonormal.1 k, mul_one] at h
    refine h.trans ?_
    linarith [mul_le_mul_of_nonneg_right hK hp2]
  · have h := (norm_fderiv_diffMatrix_le (γ := γ) (a := 0) hγ' hFm hFi hFi1 V (𝔟 k)).2
    rw [sub_zero, (𝔟).orthonormal.1 k, mul_one] at h
    refine h.trans ?_
    calc Kk * (1 + ‖V‖) ^ (γ + 1) * m1 ≤ Kk * (1 + ‖V‖) ^ (γ + 2) * m1 := by gcongr
      _ = Kk * m1 * (1 + ‖V‖) ^ (γ + 2) := by ring
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_right ?_ hp2
          have : 0 ≤ Kk * mj := by positivity
          linarith
  · have h := norm_drift_le (γ := γ) (a := 0) (by linarith) hFi1 V
    rw [sub_zero] at h
    have h3 : |((3 : ℕ) : ℝ) - 1| = 2 := by norm_num
    rw [h3] at h
    refine h.trans ?_
    calc 2 * (1 + ‖V‖) ^ (γ + 1) * m1 ≤ 2 * (1 + ‖V‖) ^ (γ + 2) * m1 := by gcongr
      _ = 2 * m1 * (1 + ‖V‖) ^ (γ + 2) := by ring
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_right ?_ hp2
          have : 0 ≤ Kk * mj := by positivity
          have : 0 ≤ Kk * m1 := by positivity
          linarith
  · have hd : ∀ j ∈ (Finset.univ : Finset (Fin 3)),
        HasFDerivAt (fun V => diffMatrix γ (Fj j) V (𝔟 j))
          (fderiv ℝ (fun V => diffMatrix γ (Fj j) V (𝔟 j)) V) V := fun j _ =>
      ((norm_fderiv_diffMatrix_le (γ := γ) (a := 0) hγ' (hFjm j) (hFji j) (hFji1 j) V
        (𝔟 j)).1).hasFDerivAt
    rw [hb_eq, (HasFDerivAt.fun_sum hd).fderiv]
    refine (norm_sum_le _ _).trans ?_
    have hj : ∀ j : Fin 3, ‖fderiv ℝ (fun V => diffMatrix γ (Fj j) V (𝔟 j)) V‖ ≤
        Kk * (1 + ‖V‖) ^ (γ + 2) * ∫ w, (1 + ‖w - 0‖) ^ (γ + 1) * |Fj j w| := by
      intro j
      have h := (norm_fderiv_diffMatrix_le (γ := γ) (a := 0) hγ' (hFjm j) (hFji j) (hFji1 j) V
        (𝔟 j)).2
      rw [sub_zero, (𝔟).orthonormal.1 j, mul_one] at h
      refine h.trans ?_
      have : 0 ≤ ∫ w, (1 + ‖w - 0‖) ^ (γ + 1) * |Fj j w| := integral_nonneg fun w => by positivity
      gcongr
    refine (Finset.sum_le_sum fun j _ => hj j).trans ?_
    rw [← Finset.mul_sum]
    calc Kk * (1 + ‖V‖) ^ (γ + 2) * mj = Kk * mj * (1 + ‖V‖) ^ (γ + 2) := by ring
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_right ?_ hp2
          have : 0 ≤ Kk * m1 := by positivity
          linarith

end KineticTheory.Landau.Implosion
