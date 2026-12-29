import PDEResLib.FluidEquations.Euler.Compressible.Implosion.LinearStability.Operator.Basic
import Mathlib.Analysis.InnerProductSpace.Completion
import PDEResLib.HyperbolicEquations.SymmetricSystems.Linear.L2.EnergyIdentity

/-!
# The spaces `X^n_η` and `X^n_{ℂ,η}` (BCGJVY (2.27), (4.6), §4.3.1)

For a weight `φ₁` (Lemma 4.1), `η ∈ ℝ` and `ϖ > 0`, the inner products (4.6) on radially symmetric
fields `W = (U, P, B)` are

  `⟨W_a, W_b⟩_{X^{2k}_η} = Σ_g w_g ∫ (Δᵏg_a · Δᵏg_b φ₁^{4k} + ϖ g_a · g_b) ⟨X⟩^η`,   `k ≥ 1`,
  `⟨W_a, W_b⟩_{X^{2k+1}_η} = Σ_g w_g ∫ (∇Δᵏg_a · ∇Δᵏg_b φ₁^{2(2k+1)} + ϖ g_a · g_b) ⟨X⟩^η`,
  `⟨W_a, W_b⟩_{X^0_η} = Σ_g w_g ∫ g_a · g_b ⟨X⟩^η`,   `(w_U, w_P, w_B) = (1, 1, 3/2)`,

(`φ_n = φ₁ⁿ` (4.3), so `φ_n² = φ₁^{2n}`). We work directly with the complex form (4.20)
`⟨f, g⟩_{X_ℂ} = ⟨f, ḡ⟩_X` (conjugate-linear in the first slot, Mathlib's convention), which on
real fields is the real inner product (4.6). `X^n_{ℂ,η}` (`XC`) is the completion of the radial
test fields (`radialTest`); the real space `X^n_η` is the closure of the real ones (`XReal`).

* `wt`, `wInner`: the symmetrizer `diag(1, 1, 1, 1, 3/2)` and the pointwise form;
* `lap`, `lapIter`: `Δ = Σᵢ ∂ᵢ²` and `Δᵏ`;
* `xInner`: the forms (4.6); `XPar`: the parameters `(φ₁, η, ϖ)`;
* `PreX`, `XC`, `ofRad`: the pre-Hilbert space of radial test fields and its completion;
* `xNestedness` (**Lemma 4.5**), `incl`: the continuous inclusions `X^n_a ⊂ X^m_b`. Proof: the
  weighted integration by parts `integral_wInner_lap` gives, for the ladder
  `N_j = ∫⟨X⟩^{2j+η}|∇ʲW|²` (`∇ʲ` = `Δ^{j/2}` or `∇Δ^{(j−1)/2}`), `N_j ≤ tN_{j+1} + K(t)N_{j−1}`
  (`ladder_step`), whence `N_m ≲ N_0 + N_n` (`ladder_interp`);
* `preOpX`: a linear map of radial test fields as a densely defined operator on `XC`.
-/

open PDEResLib (bracket bracket_pos bracket_rpow_add_two bracket_rpow_sub_one bracket_rpow_sub_two
  contDiff_bracket_rpow continuous_bracket_rpow one_le_bracket)
open Real Set MeasureTheory
open scoped ContDiff ComplexConjugate

noncomputable section

namespace FluidEquations.CompressibleEuler.Implosion

namespace LinearStability

open HyperbolicEquations (pd)

/-! ### Pointwise forms and derivatives -/

/-- The symmetrizer weights `(w_U, w_P, w_B) = (1, 1, 3/2)` (2.27). -/
def wt (c : Fin 5) : ℝ := if c = 4 then 3 / 2 else 1

/-- `wt c` is positive. -/
theorem wt_pos (c : Fin 5) : 0 < wt c := by unfold wt; split_ifs <;> norm_num

/-- The pointwise form `Σ_c w_c v̄_c u_c`. -/
def wInner (v u : St5) : ℂ := ∑ c, (wt c : ℂ) * (conj (v c) * u c)

/-- The pointwise squared norm `Σ_c w_c |v_c|²`. -/
def wNormSq (v : St5) : ℝ := ∑ c, wt c * ‖v c‖ ^ 2

/-- `wInner v v` equals `(wNormSq v : ℂ)`. -/
theorem wInner_self (v : St5) : wInner v v = (wNormSq v : ℂ) := by
  simp only [wInner, wNormSq, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_pow]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [mul_comm (conj _), Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]

/-- `wNormSq v` is nonnegative. -/
theorem wNormSq_nonneg (v : St5) : 0 ≤ wNormSq v :=
  Finset.sum_nonneg fun c _ ↦ mul_nonneg (wt_pos c).le (sq_nonneg _)

/-- If `wNormSq v = 0`, then `v` vanishes. -/
theorem wNormSq_eq_zero {v : St5} (h : wNormSq v = 0) : v = 0 := by
  rw [wNormSq, Finset.sum_eq_zero_iff_of_nonneg fun c _ ↦
    mul_nonneg (wt_pos c).le (sq_nonneg _)] at h
  ext c
  have := h c (Finset.mem_univ _)
  simpa [(wt_pos c).ne'] using this

/-- The complex conjugate of `wInner v u` equals `wInner u v`. -/
theorem conj_wInner (v u : St5) : conj (wInner v u) = wInner u v := by
  simp only [wInner, map_sum, map_mul, Complex.conj_ofReal, Complex.conj_conj]
  refine Finset.sum_congr rfl fun c _ ↦ by ring

/-- `wInner` preserves addition in the first argument. -/
theorem wInner_add_left (v v' u : St5) : wInner (v + v') u = wInner v u + wInner v' u := by
  simp only [wInner, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  simp only [PiLp.add_apply, map_add]
  ring

/-- `wInner (c • v) u` equals `conj c * wInner v u`. -/
theorem wInner_smul_left (c : ℂ) (v u : St5) : wInner (c • v) u = conj c * wInner v u := by
  simp only [wInner, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [PiLp.smul_apply, smul_eq_mul, map_mul]
  ring

/-- If `f` is continuous and `g` is continuous, then the map `fun X ↦ wInner (f X) (g X)` is
continuous. -/
theorem continuous_wInner {f g : R3 → St5} (hf : Continuous f) (hg : Continuous g) :
    Continuous fun X ↦ wInner (f X) (g X) := by
  unfold wInner
  refine continuous_finsetSum _ fun c _ ↦ continuous_const.mul ?_
  have hc : ∀ {h : R3 → St5}, Continuous h → Continuous fun X ↦ h X c := fun hh ↦
    (PiLp.continuous_apply 2 _ c).comp hh
  exact (Complex.continuous_conj.comp (hc hf)).mul (hc hg)

/-- `Δ = Σᵢ ∂ᵢ²` (equal to Mathlib's `InnerProductSpace` Laplacian). -/
def lap (W : R3 → St5) : R3 → St5 := ∑ i : Fin 3, pd i (pd i W)

/-- `Δᵏ`. -/
def lapIter (k : ℕ) : (R3 → St5) → R3 → St5 := lap^[k]

section Smooth

variable {V W : R3 → St5}

/-- If `W` is smooth, then the partial derivative of `W` in direction `i` is smooth. -/
theorem contDiff_pd (hW : ContDiff ℝ ∞ W) (i : Fin 3) : ContDiff ℝ ∞ (pd i W) :=
  (hW.fderiv_right (m := ∞) le_rfl).clm_apply contDiff_const

/-- If `W` has compact support, then the partial derivative of `W` in direction `i` has compact
support. -/
theorem hasCompactSupport_pd (hW : HasCompactSupport W) (i : Fin 3) :
    HasCompactSupport (pd i W) :=
  hW.fderiv_apply (𝕜 := ℝ) _

/-- If `V` is differentiable and `W` is differentiable, then `pd i` preserves addition. -/
theorem pd_add (hV : Differentiable ℝ V) (hW : Differentiable ℝ W) (i : Fin 3) :
    pd i (V + W) = pd i V + pd i W := by
  funext X
  simp only [pd, Pi.add_apply]
  rw [fderiv_add (hV X) (hW X)]
  rfl

/-- If `W` is differentiable, then `pd i` preserves scalar multiplication. -/
theorem pd_smul (hW : Differentiable ℝ W) (c : ℂ) (i : Fin 3) : pd i (c • W) = c • pd i W := by
  funext X
  simp only [pd, Pi.smul_apply]
  rw [fderiv_const_smul (hW X)]
  rfl

/-- The Laplacian of `W` is given pointwise by `fun X ↦ ∑ i : Fin 3, pd i (pd i W) X`. -/
theorem lap_eq (W : R3 → St5) : lap W = fun X ↦ ∑ i : Fin 3, pd i (pd i W) X := by
  funext X
  simp only [lap, Finset.sum_apply]

/-- If `W` is smooth, then the Laplacian of `W` is smooth. -/
theorem contDiff_lap (hW : ContDiff ℝ ∞ W) : ContDiff ℝ ∞ (lap W) := by
  rw [lap_eq]
  exact ContDiff.sum fun i _ ↦ contDiff_pd (contDiff_pd hW i) i

/-- If `W` has compact support, then the Laplacian of `W` has compact support. -/
theorem hasCompactSupport_lap (hW : HasCompactSupport W) : HasCompactSupport (lap W) := by
  unfold lap
  exact HasCompactSupport.finset_sum fun i _ ↦
    hasCompactSupport_pd (hasCompactSupport_pd hW i) i

/-- If `V` is smooth and `W` is smooth, then `lap` preserves addition. -/
theorem lap_add (hV : ContDiff ℝ ∞ V) (hW : ContDiff ℝ ∞ W) : lap (V + W) = lap V + lap W := by
  simp only [lap, pd_add (hV.differentiable (by simp)) (hW.differentiable (by simp)), pd_add
    ((contDiff_pd hV _).differentiable (by simp)) ((contDiff_pd hW _).differentiable (by simp)),
    Finset.sum_add_distrib]

/-- If `W` is smooth, then `lap` preserves scalar multiplication. -/
theorem lap_smul (hW : ContDiff ℝ ∞ W) (c : ℂ) : lap (c • W) = c • lap W := by
  simp only [lap, pd_smul (hW.differentiable (by simp)),
    pd_smul ((contDiff_pd hW _).differentiable (by simp)), Finset.smul_sum]

/-- If `W` is smooth, then the iterated Laplacian of `W` at order `k` is smooth. -/
theorem contDiff_lapIter (k : ℕ) (hW : ContDiff ℝ ∞ W) : ContDiff ℝ ∞ (lapIter k W) := by
  induction k generalizing W with
  | zero => exact hW
  | succ k ih => exact ih (contDiff_lap hW)

/-- If `W` has compact support, then the iterated Laplacian of `W` at order `k` has compact
support. -/
theorem hasCompactSupport_lapIter (k : ℕ) (hW : HasCompactSupport W) :
    HasCompactSupport (lapIter k W) := by
  induction k generalizing W with
  | zero => exact hW
  | succ k ih => exact ih (hasCompactSupport_lap hW)

/-- If `V` is smooth and `W` is smooth, then `lapIter k` preserves addition. -/
theorem lapIter_add (k : ℕ) (hV : ContDiff ℝ ∞ V) (hW : ContDiff ℝ ∞ W) :
    lapIter k (V + W) = lapIter k V + lapIter k W := by
  induction k generalizing V W with
  | zero => rfl
  | succ k ih =>
    change lapIter k (lap (V + W)) = lapIter k (lap V) + lapIter k (lap W)
    rw [lap_add hV hW, ih (contDiff_lap hV) (contDiff_lap hW)]

/-- If `W` is smooth, then `lapIter k` preserves scalar multiplication. -/
theorem lapIter_smul (k : ℕ) (hW : ContDiff ℝ ∞ W) (c : ℂ) :
    lapIter k (c • W) = c • lapIter k W := by
  induction k generalizing W with
  | zero => rfl
  | succ k ih =>
    change lapIter k (lap (c • W)) = c • lapIter k (lap W)
    rw [lap_smul hW, ih (contDiff_lap hW)]

end Smooth

/-! ### The inner products (4.6) -/

/-- `⟨V, W⟩_{X^0_η} = ∫ Σ_g w_g ḡ_V g_W ⟨X⟩^η`. -/
def l2Inner (η : ℝ) (V W : R3 → St5) : ℂ :=
  ∫ X, ((bracket X ^ η : ℝ) : ℂ) * wInner (V X) (W X)

/-- The top-order part of (4.6): `∫ Δᵏ V̄ · ΔᵏW φ₁^{4k} ⟨X⟩^η` for `n = 2k`, and
`∫ ∇ΔᵏV̄ · ∇ΔᵏW φ₁^{2(2k+1)} ⟨X⟩^η` for `n = 2k + 1`. -/
def topInner (φ1 : R3 → ℝ) (η : ℝ) (n : ℕ) (V W : R3 → St5) : ℂ :=
  if Even n then
    ∫ X, ((φ1 X ^ (2 * n) * bracket X ^ η : ℝ) : ℂ) *
      wInner (lapIter (n / 2) V X) (lapIter (n / 2) W X)
  else
    ∫ X, ((φ1 X ^ (2 * n) * bracket X ^ η : ℝ) : ℂ) *
      ∑ i : Fin 3, wInner (pd i (lapIter (n / 2) V) X) (pd i (lapIter (n / 2) W) X)

/-- **The `X^n_η` inner product (4.6)** (complex form (4.20)). -/
def xInner (φ1 : R3 → ℝ) (η ϖ : ℝ) : ℕ → (R3 → St5) → (R3 → St5) → ℂ
  | 0, V, W => l2Inner η V W
  | n + 1, V, W => topInner φ1 η (n + 1) V W + (ϖ : ℂ) * l2Inner η V W

/-- `‖W‖²_{X^n_η}`. -/
def xNormSq (φ1 : R3 → ℝ) (η ϖ : ℝ) (n : ℕ) (W : R3 → St5) : ℝ :=
  RCLike.re (xInner φ1 η ϖ n W W)

/-- The parameters of `X^n_η`: the weight `φ₁ > 0`, the exponent `η`, and `ϖ > 0`. -/
structure XPar where
  /-- The weight `φ₁`. -/
  φ1 : R3 → ℝ
  /-- The weight `φ₁` is continuous. -/
  continuous_φ1 : Continuous φ1
  /-- The decay exponent `η`. -/
  η : ℝ
  /-- The constant `ϖ`. -/
  ϖ : ℝ
  /-- The constant `ϖ` is positive. -/
  ϖ_pos : 0 < ϖ

/-! #### Algebraic properties on radial test fields -/

section Props

variable (p : XPar) (n : ℕ)

/-- `φ ^ (2 * n)` is nonnegative. -/
theorem phi_pow_nonneg (φ : ℝ) (n : ℕ) : 0 ≤ φ ^ (2 * n) := by
  rw [pow_mul]; positivity

/-- The real density of `l2Inner η W W`. -/
theorem l2Inner_self (η : ℝ) (W : R3 → St5) :
    l2Inner η W W = ((∫ X, bracket X ^ η * wNormSq (W X) : ℝ) : ℂ) := by
  unfold l2Inner
  simp only [wInner_self, ← Complex.ofReal_mul]
  exact integral_complex_ofReal

/-- `∫ X, bracket X ^ η * wNormSq (W X)` is nonnegative. -/
theorem l2_density_nonneg (η : ℝ) (W : R3 → St5) :
    0 ≤ ∫ X, bracket X ^ η * wNormSq (W X) :=
  integral_nonneg fun X ↦ mul_nonneg (Real.rpow_pos_of_pos (bracket_pos X) η).le
    (wNormSq_nonneg _)

/-- The real density of `topInner`. -/
theorem topInner_self (φ1 : R3 → ℝ) (η : ℝ) (n : ℕ) (W : R3 → St5) :
    ∃ T : ℝ, 0 ≤ T ∧ topInner φ1 η n W W = (T : ℂ) := by
  unfold topInner
  split_ifs
  · refine ⟨∫ X, φ1 X ^ (2 * n) * bracket X ^ η * wNormSq (lapIter (n / 2) W X),
      integral_nonneg fun X ↦ mul_nonneg (mul_nonneg (phi_pow_nonneg _ _)
        (Real.rpow_pos_of_pos (bracket_pos X) η).le) (wNormSq_nonneg _), ?_⟩
    simp only [wInner_self, ← Complex.ofReal_mul]
    exact integral_complex_ofReal
  · refine ⟨∫ X, φ1 X ^ (2 * n) * bracket X ^ η *
      ∑ i : Fin 3, wNormSq (pd i (lapIter (n / 2) W) X),
      integral_nonneg fun X ↦ mul_nonneg (mul_nonneg (phi_pow_nonneg _ _)
        (Real.rpow_pos_of_pos (bracket_pos X) η).le)
          (Finset.sum_nonneg fun _ _ ↦ wNormSq_nonneg _), ?_⟩
    simp only [wInner_self, ← Complex.ofReal_sum, ← Complex.ofReal_mul]
    exact integral_complex_ofReal

/-- The (real, nonnegative) densities of `‖W‖²_{X^n}`. -/
theorem xInner_self_eq (W : R3 → St5) :
    xInner p.φ1 p.η p.ϖ n W W = ((xNormSq p.φ1 p.η p.ϖ n W : ℝ) : ℂ) ∧
      0 ≤ xNormSq p.φ1 p.η p.ϖ n W := by
  have key : ∃ a : ℝ, 0 ≤ a ∧ xInner p.φ1 p.η p.ϖ n W W = (a : ℂ) := by
    cases n with
    | zero => exact ⟨_, l2_density_nonneg p.η W, l2Inner_self p.η W⟩
    | succ n =>
      obtain ⟨T, hT, hTe⟩ := topInner_self p.φ1 p.η (n + 1) W
      refine ⟨T + p.ϖ * ∫ X, bracket X ^ p.η * wNormSq (W X),
        add_nonneg hT (mul_nonneg p.ϖ_pos.le (l2_density_nonneg p.η W)), ?_⟩
      simp only [xInner, hTe, l2Inner_self]
      push_cast; ring
  obtain ⟨a, ha, he⟩ := key
  have : xNormSq p.φ1 p.η p.ϖ n W = a := by simp [xNormSq, he]
  rw [this]
  exact ⟨he, ha⟩

/-- Assume `c` is continuous, `F` is continuous, `G` is continuous, and `G` has compact support.
Then `fun X ↦ (c X : ℂ) * wInner (F X) (G X)` is integrable. -/
theorem integrable_wInner {c : R3 → ℝ} (hc : Continuous c) {F G : R3 → St5}
    (hF : Continuous F) (hG : Continuous G) (hGc : HasCompactSupport G) :
    Integrable fun X ↦ (c X : ℂ) * wInner (F X) (G X) := by
  refine ((Complex.continuous_ofReal.comp hc).mul
    (continuous_wInner hF hG)).integrable_of_hasCompactSupport (hGc.mono fun X hX h0 ↦ hX ?_)
  simp [h0, wInner]

/-- The complex conjugate of `(∫ X, (c X : ℂ) * wInner (F X) (G X))` is the integral `∫ X, (c X :
ℂ) * wInner (G X) (F X)`. -/
theorem conj_integral_mul_wInner (c : R3 → ℝ) (F G : R3 → St5) :
    conj (∫ X, (c X : ℂ) * wInner (F X) (G X)) = ∫ X, (c X : ℂ) * wInner (G X) (F X) := by
  rw [← integral_conj]
  congr 1; funext X
  rw [map_mul, Complex.conj_ofReal, conj_wInner]

/-- The complex conjugate of `xInner p.φ1 p.η p.ϖ n (W : R3 → St5) V` equals `xInner p.φ1 p.η p.ϖ
n (V : R3 → St5) W`. -/
theorem xInner_conj (V W : radialTest) :
    conj (xInner p.φ1 p.η p.ϖ n (W : R3 → St5) V) = xInner p.φ1 p.η p.ϖ n (V : R3 → St5) W := by
  cases n with
  | zero => exact conj_integral_mul_wInner _ _ _
  | succ n =>
    have htop : conj (topInner p.φ1 p.η (n + 1) (W : R3 → St5) V) =
        topInner p.φ1 p.η (n + 1) (V : R3 → St5) W := by
      unfold topInner
      split_ifs
      · exact conj_integral_mul_wInner _ _ _
      · rw [← integral_conj]
        exact integral_congr_ae (ae_of_all _ fun X ↦ by
          simp only [map_mul, map_sum, Complex.conj_ofReal, conj_wInner])
    simp only [xInner, map_add, map_mul, Complex.conj_ofReal, l2Inner,
      conj_integral_mul_wInner, htop]

section Lin

variable (U V W : radialTest)

/-- The iterated Laplacian of `((U + V : radialTest) : R3 → St5)` at order `k` equals `lapIter k
(U : R3 → St5) + lapIter k (V : R3 → St5)`. -/
theorem lapIter_add' (k : ℕ) : lapIter k ((U + V : radialTest) : R3 → St5) =
    lapIter k (U : R3 → St5) + lapIter k (V : R3 → St5) :=
  lapIter_add k U.property.1 V.property.1

/-- The iterated Laplacian of `((c • V : radialTest) : R3 → St5)` at order `k` equals `c • lapIter
k (V : R3 → St5)`. -/
theorem lapIter_smul' (k : ℕ) (c : ℂ) : lapIter k ((c • V : radialTest) : R3 → St5) =
    c • lapIter k (V : R3 → St5) :=
  lapIter_smul k V.property.1 c

/-- Assume `c` is continuous, `F1` is continuous, `F2` is continuous, `G` is continuous, and `G`
has compact support. Then `∫ X, (c X : ℂ) * wInner (F1 X + F2 X) (G X)` equals `(∫ X, (c X : ℂ) *
wInner (F1 X) (G X)) + ∫ X, (c X : ℂ) * wInner (F2 X) (G X)`. -/
theorem integral_mul_wInner_add {c : R3 → ℝ} (hc : Continuous c) {F1 F2 G : R3 → St5}
    (h1 : Continuous F1) (h2 : Continuous F2) (hG : Continuous G) (hGc : HasCompactSupport G) :
    ∫ X, (c X : ℂ) * wInner (F1 X + F2 X) (G X) =
      (∫ X, (c X : ℂ) * wInner (F1 X) (G X)) + ∫ X, (c X : ℂ) * wInner (F2 X) (G X) := by
  simp only [wInner_add_left, mul_add]
  exact integral_add (integrable_wInner hc h1 hG hGc) (integrable_wInner hc h2 hG hGc)

/-- If `φ1` is continuous, then the map `fun X ↦ φ1 X ^ (2 * n) * bracket X ^ η` is continuous.
-/
theorem cont_phi (φ1 : R3 → ℝ) (hφ : Continuous φ1) (η : ℝ) (n : ℕ) :
    Continuous fun X ↦ φ1 X ^ (2 * n) * bracket X ^ η :=
  (hφ.pow _).mul (continuous_bracket_rpow η)

/-- `xInner p.φ1 p.η p.ϖ n ((U + V : radialTest) : R3 → St5) W` equals `xInner p.φ1 p.η p.ϖ n (U :
R3 → St5) W + xInner p.φ1 p.η p.ϖ n (V : R3 → St5) W`. -/
theorem xInner_add_left' :
    xInner p.φ1 p.η p.ϖ n ((U + V : radialTest) : R3 → St5) W =
      xInner p.φ1 p.η p.ϖ n (U : R3 → St5) W + xInner p.φ1 p.η p.ϖ n (V : R3 → St5) W := by
  have hU := U.property.1
  have hV := V.property.1; have hW := W.property.1; have hWc := W.property.2.1
  have hl : l2Inner p.η ((U + V : radialTest) : R3 → St5) W =
      l2Inner p.η (U : R3 → St5) W + l2Inner p.η (V : R3 → St5) W := by
    unfold l2Inner
    simp only [Submodule.coe_add, Pi.add_apply]
    exact integral_mul_wInner_add (continuous_bracket_rpow p.η) hU.continuous hV.continuous
      hW.continuous hWc
  cases n with
  | zero => exact hl
  | succ n =>
    simp only [xInner, hl, mul_add]
    have ht : topInner p.φ1 p.η (n + 1) ((U + V : radialTest) : R3 → St5) W =
        topInner p.φ1 p.η (n + 1) (U : R3 → St5) W +
          topInner p.φ1 p.η (n + 1) (V : R3 → St5) W := by
      unfold topInner
      rw [lapIter_add' U V]
      have cU := contDiff_lapIter ((n + 1) / 2) hU
      have cV := contDiff_lapIter ((n + 1) / 2) hV
      have cW := contDiff_lapIter ((n + 1) / 2) hW
      have sW := hasCompactSupport_lapIter ((n + 1) / 2) hWc
      split_ifs
      · simp only [Pi.add_apply]
        exact integral_mul_wInner_add (cont_phi _ p.continuous_φ1 _ _) cU.continuous
          cV.continuous cW.continuous sW
      · have hint : ∀ F : R3 → St5, ContDiff ℝ ∞ F → Integrable fun X ↦
            ((p.φ1 X ^ (2 * (n + 1)) * bracket X ^ p.η : ℝ) : ℂ) *
              ∑ i : Fin 3, wInner (pd i F X) (pd i (lapIter ((n + 1) / 2) (W : R3 → St5)) X) :=
          fun F hF ↦ by
            simp only [Finset.mul_sum]
            exact integrable_finsetSum _ fun i _ ↦ integrable_wInner
              (cont_phi _ p.continuous_φ1 _ _) (contDiff_pd hF i).continuous
              (contDiff_pd cW i).continuous (hasCompactSupport_pd sW i)
        simp only [pd_add (cU.differentiable (by simp)) (cV.differentiable (by simp)), Pi.add_apply,
          wInner_add_left, Finset.sum_add_distrib, mul_add]
        exact integral_add (hint _ cU) (hint _ cV)
    rw [ht]; ring

/-- `xInner p.φ1 p.η p.ϖ n ((c • V : radialTest) : R3 → St5) W` equals `conj c * xInner p.φ1 p.η
p.ϖ n (V : R3 → St5) W`. -/
theorem xInner_smul_left' (c : ℂ) :
    xInner p.φ1 p.η p.ϖ n ((c • V : radialTest) : R3 → St5) W =
      conj c * xInner p.φ1 p.η p.ϖ n (V : R3 → St5) W := by
  have hV := V.property.1
  have hl : l2Inner p.η ((c • V : radialTest) : R3 → St5) W =
      conj c * l2Inner p.η (V : R3 → St5) W := by
    unfold l2Inner
    rw [← integral_const_mul]
    congr 1; funext X
    simp only [Submodule.coe_smul, Pi.smul_apply, wInner_smul_left]; ring
  cases n with
  | zero => exact hl
  | succ n =>
    simp only [xInner, hl]
    have ht : topInner p.φ1 p.η (n + 1) ((c • V : radialTest) : R3 → St5) W =
        conj c * topInner p.φ1 p.η (n + 1) (V : R3 → St5) W := by
      unfold topInner
      rw [lapIter_smul' V]
      have cV := contDiff_lapIter ((n + 1) / 2) hV
      split_ifs
      · rw [← integral_const_mul]
        congr 1; funext X
        simp only [Pi.smul_apply, wInner_smul_left]; ring
      · rw [← integral_const_mul]
        congr 1; funext X
        simp only [pd_smul (cV.differentiable (by simp)), Pi.smul_apply, wInner_smul_left,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [ht]; ring

end Lin

/-- `xInner p.φ1 p.η p.ϖ n ((U + V : radialTest) : R3 → St5) W` equals `xInner p.φ1 p.η p.ϖ n (U :
R3 → St5) W + xInner p.φ1 p.η p.ϖ n (V : R3 → St5) W`. -/
theorem xInner_add_left (U V W : radialTest) :
    xInner p.φ1 p.η p.ϖ n ((U + V : radialTest) : R3 → St5) W =
      xInner p.φ1 p.η p.ϖ n (U : R3 → St5) W + xInner p.φ1 p.η p.ϖ n (V : R3 → St5) W :=
  xInner_add_left' p n U V W

/-- `xInner p.φ1 p.η p.ϖ n ((c • V : radialTest) : R3 → St5) W` equals `conj c * xInner p.φ1 p.η
p.ϖ n (V : R3 → St5) W`. -/
theorem xInner_smul_left (V W : radialTest) (c : ℂ) :
    xInner p.φ1 p.η p.ϖ n ((c • V : radialTest) : R3 → St5) W =
      conj c * xInner p.φ1 p.η p.ϖ n (V : R3 → St5) W :=
  xInner_smul_left' p n V W c

/-- If `xInner p.φ1 p.η p.ϖ n (W : R3 → St5) W = 0`, then `W` vanishes. -/
theorem eq_zero_of_xInner_self (W : radialTest)
    (h : xInner p.φ1 p.η p.ϖ n (W : R3 → St5) W = 0) : W = 0 := by
  have hL : ∫ X, bracket X ^ p.η * wNormSq ((W : R3 → St5) X) = 0 := by
    cases n with
    | zero => rw [xInner, l2Inner_self] at h; exact_mod_cast h
    | succ n =>
      obtain ⟨T, hT, hTe⟩ := topInner_self p.φ1 p.η (n + 1) (W : R3 → St5)
      rw [xInner, hTe, l2Inner_self] at h
      have h' : T + p.ϖ * ∫ X, bracket X ^ p.η * wNormSq ((W : R3 → St5) X) = 0 := by
        exact_mod_cast h
      have h0 := l2_density_nonneg p.η (W : R3 → St5)
      have := p.ϖ_pos
      nlinarith [mul_nonneg this.le h0]
  have hc : Continuous fun X ↦ bracket X ^ p.η * wNormSq ((W : R3 → St5) X) :=
    (continuous_bracket_rpow _).mul (by have := W.property.1.continuous; unfold wNormSq; fun_prop)
  have hi : Integrable fun X ↦ bracket X ^ p.η * wNormSq ((W : R3 → St5) X) :=
    hc.integrable_of_hasCompactSupport
      (W.property.2.1.mono fun X hX h0 ↦ hX (by simp [h0, wNormSq]))
  have hnn : 0 ≤ fun X ↦ bracket X ^ p.η * wNormSq ((W : R3 → St5) X) := fun X ↦
    mul_nonneg (Real.rpow_pos_of_pos (bracket_pos X) _).le (wNormSq_nonneg _)
  have hz := (integral_eq_zero_iff_of_nonneg hnn hi).1 hL
  have hz' := (Continuous.ae_eq_iff_eq volume hc continuous_const).1 hz
  ext1; funext X
  have := congrFun hz' X
  have hw := wNormSq_eq_zero ((mul_eq_zero.1 this).resolve_left
    (Real.rpow_pos_of_pos (bracket_pos X) _).ne')
  simpa using hw

end Props

/-! ### The Hilbert spaces `X^n_{ℂ,η}` -/

set_option linter.unusedVariables false in
/-- Radial test fields with the `X^n_η` inner product. -/
def PreX (p : XPar) (n : ℕ) : Type := ↥radialTest

namespace PreX

variable {p : XPar} {n : ℕ}

/-- The additive group structure of the radial test fields. -/
instance : AddCommGroup (PreX p n) := inferInstanceAs (AddCommGroup ↥radialTest)

/-- The complex vector space structure of the radial test fields. -/
instance : Module ℂ (PreX p n) := inferInstanceAs (Module ℂ ↥radialTest)

/-- The underlying field. -/
def toFun (W : PreX p n) : R3 → St5 := (show ↥radialTest from W).val

/-- The inner-product core. -/
@[reducible] def core : InnerProductSpace.Core ℂ (PreX p n) where
  inner V W := xInner p.φ1 p.η p.ϖ n V.toFun W.toFun
  conj_inner_symm V W := xInner_conj p n V W
  re_inner_nonneg W := by
    rw [(xInner_self_eq p n W.toFun).1]
    simpa using (xInner_self_eq p n W.toFun).2
  add_left U V W := xInner_add_left p n U V W
  smul_left V W c := xInner_smul_left p n V W c
  definite W h := eq_zero_of_xInner_self p n W h

/-- The norm of `X^n_η` on the radial test fields. -/
instance : NormedAddCommGroup (PreX p n) :=
  @InnerProductSpace.Core.toNormedAddCommGroup ℂ _ _ _ _ core

/-- The inner product of `X^n_η` on the radial test fields. -/
instance : InnerProductSpace ℂ (PreX p n) := InnerProductSpace.ofCore core.toCore

end PreX

/-- **The Hilbert space `X^n_{ℂ,η}`** (§4.3.1): the completion of the radial test fields. -/
abbrev XC (p : XPar) (n : ℕ) := UniformSpace.Completion (PreX p n)

/-- A radial test field as an element of `X^n_{ℂ,η}`. -/
def ofRad {p : XPar} {n : ℕ} (W : radialTest) : XC p n :=
  ((show PreX p n from W : PreX p n) : XC p n)

/-- `ofRad` as a linear map. -/
def ofRadL (p : XPar) (n : ℕ) : radialTest →ₗ[ℂ] XC p n where
  toFun := ofRad
  map_add' V W := by
    simp only [ofRad]
    exact UniformSpace.Completion.coe_add (show PreX p n from V) (show PreX p n from W)
  map_smul' c W := by
    simp only [ofRad, RingHom.id_apply]
    exact UniformSpace.Completion.coe_smul c (show PreX p n from W)

/-- `ofRadL p n` is injective. -/
theorem ofRadL_injective (p : XPar) (n : ℕ) : Function.Injective (ofRadL p n) :=
  UniformSpace.Completion.coe_injective (PreX p n)

/-- The squared norm of `(ofRad W : XC p n)` equals `xNormSq p.φ1 p.η p.ϖ n W`. -/
theorem norm_ofRad_sq {p : XPar} {n : ℕ} (W : radialTest) :
    ‖(ofRad W : XC p n)‖ ^ 2 = xNormSq p.φ1 p.η p.ϖ n W := by
  rw [ofRad, UniformSpace.Completion.norm_coe, ← inner_self_eq_norm_sq (𝕜 := ℂ)]
  rfl

/-- `inner ℂ (ofRad V : XC p n) (ofRad W)` equals `xInner p.φ1 p.η p.ϖ n V W`. -/
theorem inner_ofRad {p : XPar} {n : ℕ} (V W : radialTest) :
    inner ℂ (ofRad V : XC p n) (ofRad W) = xInner p.φ1 p.η p.ϖ n V W := by
  rw [ofRad, ofRad, UniformSpace.Completion.inner_coe]
  rfl

/-- `(ofRad : radialTest → XC p n)` has dense range. -/
theorem denseRange_ofRad (p : XPar) (n : ℕ) : DenseRange (ofRad : radialTest → XC p n) :=
  UniformSpace.Completion.denseRange_coe (α := PreX p n)

/-- The real subspace `X^n_η ⊂ X^n_{ℂ,η}`: the closure of the real radial test fields. -/
def XReal (p : XPar) (n : ℕ) : Submodule ℝ (XC p n) :=
  (Submodule.span ℝ (ofRad '' {W : radialTest | IsRealField W})).topologicalClosure

/-! ### Lemma 4.5 and the inclusions -/

/-! #### Integration by parts and the ladder `N_j = ∫⟨X⟩^{2j+η}|∇ʲW|²` -/

/-- If `Φ` is differentiable at `X` and `Ψ` is differentiable at `X`, then `fun Y ↦ wInner (Φ Y)
(Ψ Y)` is differentiable at `X` and `fderiv ℝ (fun Y ↦ wInner (Φ Y) (Ψ Y)) X v` equals `wInner
(fderiv ℝ Φ X v) (Ψ X) + wInner (Φ X) (fderiv ℝ Ψ X v)`. -/
theorem fderiv_wInner_apply {Φ Ψ : R3 → St5} {X : R3} (hΦ : DifferentiableAt ℝ Φ X)
    (hΨ : DifferentiableAt ℝ Ψ X) (v : R3) :
    DifferentiableAt ℝ (fun Y ↦ wInner (Φ Y) (Ψ Y)) X ∧
    fderiv ℝ (fun Y ↦ wInner (Φ Y) (Ψ Y)) X v =
      wInner (fderiv ℝ Φ X v) (Ψ X) + wInner (Φ X) (fderiv ℝ Ψ X v) := by
  set P : Fin 5 → St5 →L[ℝ] ℂ := fun c ↦ (EuclideanSpace.proj c : St5 →L[ℂ] ℂ).restrictScalars ℝ
  have hc : ∀ c : Fin 5, HasFDerivAt (fun Y ↦ (wt c : ℂ) * (conj (Φ Y c) * Ψ Y c))
      ((wt c : ℂ) • (conj (Φ X c) • (P c ∘L fderiv ℝ Ψ X) + Ψ X c •
        (Complex.conjCLE.toContinuousLinearMap ∘L (P c ∘L fderiv ℝ Φ X)))) X := by
    intro c
    have h1 : HasFDerivAt (fun Y ↦ Φ Y c) (P c ∘L fderiv ℝ Φ X) X :=
      (P c).hasFDerivAt.comp X hΦ.hasFDerivAt
    have h2 : HasFDerivAt (fun Y ↦ Ψ Y c) (P c ∘L fderiv ℝ Ψ X) X :=
      (P c).hasFDerivAt.comp X hΨ.hasFDerivAt
    have h3 := (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp X h1)
    exact ((h3.mul h2).const_mul (wt c : ℂ))
  have hs := HasFDerivAt.fun_sum (u := Finset.univ) fun c _ ↦ hc c
  have he : (fun Y ↦ wInner (Φ Y) (Ψ Y)) =
      fun Y ↦ ∑ c ∈ Finset.univ, (wt c : ℂ) * (conj (Φ Y c) * Ψ Y c) := rfl
  rw [he]
  refine ⟨hs.differentiableAt, ?_⟩
  rw [hs.fderiv, wInner, wInner, ← Finset.sum_add_distrib, sum_apply]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  simp only [smul_apply, add_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
    ContinuousLinearMap.coe_restrictScalars', smul_eq_mul, P]
  simp
  ring

/-- If `F` is smooth and `G` is smooth, then the map `fun X ↦ wInner (F X) (G X)` is smooth. -/
theorem contDiff_wInner {F G : R3 → St5} (hF : ContDiff ℝ ∞ F) (hG : ContDiff ℝ ∞ G) :
    ContDiff ℝ ∞ fun X ↦ wInner (F X) (G X) := by
  unfold wInner
  refine ContDiff.sum fun c _ ↦ contDiff_const.mul ?_
  exact (Complex.conjCLE.contDiff.comp ((contDiff_piLp (p := 2)).1 hF c)).mul
    ((contDiff_piLp (p := 2)).1 hG c)

/-- `wInner v (∑ i ∈ s, u i)` expands as the sum `∑ i ∈ s, wInner v (u i)`. -/
theorem wInner_sum_right {ι : Type*} (s : Finset ι) (v : St5) (u : ι → St5) :
    wInner v (∑ i ∈ s, u i) = ∑ i ∈ s, wInner v (u i) := by
  simp only [wInner, WithLp.ofLp_sum, Finset.sum_apply, Finset.mul_sum]
  exact Finset.sum_comm

/-- If `X` lies outside the topological support of `F`, then `pd i F X` vanishes. -/
theorem pd_eq_zero_of_notMem {F : R3 → St5} {X : R3} (hX : X ∉ tsupport F) (i : Fin 3) :
    pd i F X = 0 := by
  simp [pd, fderiv_of_notMem_tsupport ℝ hX]

/-- **Integration by parts** with a weight:
`∫ w ⟨F, ΔH⟩ = −∫ w Σᵢ⟨∂ᵢF, ∂ᵢH⟩ − ∫ Σᵢ ∂ᵢw ⟨F, ∂ᵢH⟩`. -/
theorem integral_wInner_lap {w : R3 → ℝ} (hw : ContDiff ℝ ∞ w) {F H : R3 → St5}
    (hF : ContDiff ℝ ∞ F) (hFc : HasCompactSupport F) (hH : ContDiff ℝ ∞ H) :
    ∫ X, (w X : ℂ) * wInner (F X) (lap H X) =
      -(∫ X, (w X : ℂ) * ∑ i : Fin 3, wInner (pd i F X) (pd i H X)) -
        ∫ X, ∑ i : Fin 3, (fderiv ℝ w X (e3 i) : ℂ) * wInner (F X) (pd i H X) := by
  have hpdH : ∀ i, ContDiff ℝ ∞ (pd i H) := fun i ↦ contDiff_pd hH i
  have hpdF : ∀ i, ContDiff ℝ ∞ (pd i F) := fun i ↦ contDiff_pd hF i
  have hcw : ContDiff ℝ ∞ fun X ↦ (w X : ℂ) := Complex.ofRealCLM.contDiff.comp hw
  -- `φᵢ = w ⟨F, ∂ᵢH⟩`
  have hφ : ∀ i : Fin 3, ContDiff ℝ ∞ fun X ↦ (w X : ℂ) * wInner (F X) (pd i H X) := by
    intro i
    exact hcw.mul (contDiff_wInner hF (hpdH i))
  have hφc : ∀ i : Fin 3, HasCompactSupport fun X ↦ (w X : ℂ) * wInner (F X) (pd i H X) :=
    fun i ↦ hFc.mono fun X hX h0 ↦ hX (by simp [h0, wInner])
  have hzero : ∀ i : Fin 3,
      ∫ X, fderiv ℝ (fun X ↦ (w X : ℂ) * wInner (F X) (pd i H X)) X (e3 i) = 0 := fun i ↦
    HyperbolicEquations.SymmetricSystem.integral_fderiv_apply_eq_zero_of_isTestScalar
      (hφ i) (hφc i) _
  have hwd : Differentiable ℝ w := hw.differentiable (by simp)
  have hder : ∀ i X, fderiv ℝ (fun X ↦ (w X : ℂ) * wInner (F X) (pd i H X)) X (e3 i) =
      (fderiv ℝ w X (e3 i) : ℂ) * wInner (F X) (pd i H X) +
        (w X : ℂ) * wInner (pd i F X) (pd i H X) + (w X : ℂ) * wInner (F X) (pd i (pd i H) X) := by
    intro i X
    have hFd : DifferentiableAt ℝ F X := hF.differentiable (by simp) X
    have hHd : DifferentiableAt ℝ (pd i H) X := (hpdH i).differentiable (by simp) X
    obtain ⟨hgd, hg⟩ := fderiv_wInner_apply hFd hHd (e3 i)
    have hcd : DifferentiableAt ℝ (fun X ↦ (w X : ℂ)) X := hcw.differentiable (by simp) X
    rw [fderiv_fun_mul hcd hgd]
    simp only [add_apply, smul_apply, smul_eq_mul, hg]
    have hwc : fderiv ℝ (fun X ↦ (w X : ℂ)) X (e3 i) = (fderiv ℝ w X (e3 i) : ℂ) := by
      have := (Complex.ofRealCLM.hasFDerivAt.comp X (hwd X).hasFDerivAt).fderiv
      rw [show (fun X ↦ (w X : ℂ)) = Complex.ofRealCLM ∘ w from rfl, this]
      rfl
    rw [hwc]
    simp only [pd]
    ring
  -- integrability
  have hint : ∀ {f : R3 → ℂ}, Continuous f → (∀ X, X ∉ tsupport F → f X = 0) →
      Integrable f := fun hc h0 ↦ hc.integrable_of_hasCompactSupport
        (hFc.mono' fun X hX ↦ by by_contra h; exact hX (h0 X h))
  have hz : ∀ X, X ∉ tsupport F → F X = 0 := fun X hX ↦ image_eq_zero_of_notMem_tsupport hX
  have i1 : Integrable fun X ↦ (w X : ℂ) * wInner (F X) (lap H X) :=
    hint (hcw.mul (contDiff_wInner hF (contDiff_lap hH))).continuous fun X hX ↦ by
      simp [hz X hX, wInner]
  have i2 : Integrable fun X ↦ (w X : ℂ) * ∑ i : Fin 3, wInner (pd i F X) (pd i H X) :=
    hint (hcw.mul (ContDiff.sum fun i _ ↦ contDiff_wInner (hpdF i) (hpdH i))).continuous
      fun X hX ↦ by simp [pd_eq_zero_of_notMem hX, wInner]
  have i3 : Integrable fun X ↦ ∑ i : Fin 3, (fderiv ℝ w X (e3 i) : ℂ) * wInner (F X) (pd i H X) :=
    hint (ContDiff.sum fun i _ ↦ (Complex.ofRealCLM.contDiff.comp
      ((hw.fderiv_right (m := ∞) le_rfl).clm_apply contDiff_const)).mul
        (contDiff_wInner hF (hpdH i))).continuous fun X hX ↦ by simp [hz X hX, wInner]
  have hsum : ∀ X, ∑ i : Fin 3, fderiv ℝ (fun X ↦ (w X : ℂ) * wInner (F X) (pd i H X)) X (e3 i)
      = (w X : ℂ) * wInner (F X) (lap H X) +
        (w X : ℂ) * ∑ i : Fin 3, wInner (pd i F X) (pd i H X) +
        ∑ i : Fin 3, (fderiv ℝ w X (e3 i) : ℂ) * wInner (F X) (pd i H X) := by
    intro X
    simp only [hder, Finset.sum_add_distrib, lap_eq, wInner_sum_right, Finset.mul_sum]
    ring
  have h0 : ∫ X, ∑ i : Fin 3, fderiv ℝ (fun X ↦ (w X : ℂ) * wInner (F X) (pd i H X)) X (e3 i)
      = 0 := by
    rw [integral_finsetSum _ fun i _ ↦ ?_]
    · simp [hzero]
    · exact ((hφ i).continuous_fderiv (by simp)).clm_apply continuous_const
        |>.integrable_of_hasCompactSupport ((hφc i).fderiv_apply (𝕜 := ℝ) _)
  simp only [hsum] at h0
  rw [integral_add (f := fun X ↦ (w X : ℂ) * wInner (F X) (lap H X) +
    (w X : ℂ) * ∑ i : Fin 3, wInner (pd i F X) (pd i H X)) (i1.add i2) i3,
    integral_add i1 i2] at h0
  linear_combination h0

/-! ### Pointwise bounds -/

/-- If `0 < s`, then `x * y` is bounded above by `(s * x ^ 2 + s⁻¹ * y ^ 2) / 2`. -/
theorem norm_mul_le_amgm (x y s : ℝ) (hs : 0 < s) : x * y ≤ (s * x ^ 2 + s⁻¹ * y ^ 2) / 2 := by
  have h : 0 ≤ (s * x - y) ^ 2 / s := div_nonneg (sq_nonneg _) hs.le
  have e : (s * x - y) ^ 2 / s = s * x ^ 2 + s⁻¹ * y ^ 2 - 2 * (x * y) := by
    field_simp; ring
  linarith

/-- If `0 < s`, then the norm of `wInner a b` is bounded above by `(s * wNormSq a + s⁻¹ * wNormSq
b) / 2`. -/
theorem norm_wInner_le_amgm (a b : St5) {s : ℝ} (hs : 0 < s) :
    ‖wInner a b‖ ≤ (s * wNormSq a + s⁻¹ * wNormSq b) / 2 := by
  unfold wInner wNormSq
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_div]
  refine Finset.sum_le_sum fun c _ ↦ ?_
  have hw := wt_pos c
  rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hw]
  have := norm_mul_le_amgm ‖a c‖ ‖b c‖ s hs
  have := mul_le_mul_of_nonneg_left this hw.le
  linarith

/-- The map `fun X ↦ bracket X ^ e` is given pointwise by `fun X ↦ gsq X ^ (e / 2)`. -/
theorem bracket_rpow_eq_gsq (e : ℝ) : (fun X ↦ bracket X ^ e) = fun X ↦ gsq X ^ (e / 2) := by
  funext X
  rw [bracket, Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]
  congr 1; ring

/-- There exists `M : ℝ` such that `M` is nonnegative and for every `X (i : Fin 3)`, the absolute
value of `fderiv ℝ (fun X ↦ bracket X ^ e) X (e3 i)` is bounded above by `M * bracket X ^ (e -
1)`. -/
theorem exists_deriv_bracket_rpow (e : ℝ) : ∃ M : ℝ, 0 ≤ M ∧ ∀ X (i : Fin 3),
    |fderiv ℝ (fun X ↦ bracket X ^ e) X (e3 i)| ≤ M * bracket X ^ (e - 1) := by
  obtain ⟨C, hC⟩ := norm_iteratedFDeriv_gpow_le 1 (e / 2)
  refine ⟨|C|, abs_nonneg _, fun X i ↦ ?_⟩
  have h := hC X
  rw [norm_iteratedFDeriv_one, ← bracket_rpow_eq_gsq] at h
  have hg : gsq X ^ (e / 2 - ((1 : ℕ) : ℝ) / 2) = bracket X ^ (e - 1) := by
    have := congrFun (bracket_rpow_eq_gsq (e - 1)) X
    rw [this]; congr 1; push_cast; ring
  rw [hg] at h
  rw [← Real.norm_eq_abs]
  refine ((fderiv ℝ _ X).le_opNorm _).trans ?_
  have he : ‖e3 i‖ = 1 := by simp [e3]
  rw [he, mul_one]
  exact h.trans (mul_le_mul_of_nonneg_right (le_abs_self _)
    (Real.rpow_pos_of_pos (bracket_pos X) _).le)

/-! ### The ladder of weighted norms -/

/-- The density of the `j`-th rung: `|Δᵏ W|²` (`j = 2k`) or `Σᵢ|∂ᵢΔᵏ W|²` (`j = 2k + 1`). -/
def ladD (W : R3 → St5) (j : ℕ) (X : R3) : ℝ :=
  if Even j then wNormSq (lapIter (j / 2) W X)
  else ∑ i : Fin 3, wNormSq (pd i (lapIter (j / 2) W) X)

/-- `N_j = ∫ ⟨X⟩^{2j+η} hd_j`. -/
def ladN (η : ℝ) (W : R3 → St5) (j : ℕ) : ℝ := ∫ X, bracket X ^ (2 * (j : ℝ) + η) * ladD W j X

/-- `ladD W j X` is nonnegative. -/
theorem hd_nonneg (W : R3 → St5) (j : ℕ) (X : R3) : 0 ≤ ladD W j X := by
  unfold ladD; split_ifs
  · exact wNormSq_nonneg _
  · exact Finset.sum_nonneg fun _ _ ↦ wNormSq_nonneg _

/-- If `F` is continuous, then the map `fun X ↦ wNormSq (F X)` is continuous. -/
theorem continuous_wNormSq' {F : R3 → St5} (hF : Continuous F) :
    Continuous fun X ↦ wNormSq (F X) := by
  unfold wNormSq
  exact continuous_finsetSum _ fun c _ ↦ continuous_const.mul
    ((continuous_norm.comp ((PiLp.continuous_apply 2 _ c).comp hF)).pow 2)

/-- If `W` is smooth and `W` has compact support, then `fun X ↦ bracket X ^ e * ladD W j X` is
integrable. -/
theorem integrable_dens {W : R3 → St5} (hW : ContDiff ℝ ∞ W) (hWc : HasCompactSupport W)
    (j : ℕ) (e : ℝ) : Integrable fun X ↦ bracket X ^ e * ladD W j X := by
  have hG := contDiff_lapIter (j / 2) hW
  have hGc := hasCompactSupport_lapIter (j / 2) hWc
  refine Continuous.integrable_of_hasCompactSupport ?_ (hGc.mono' fun X hX ↦ ?_)
  · refine (contDiff_bracket_rpow e).continuous.mul ?_
    unfold ladD; split_ifs
    · exact continuous_wNormSq' hG.continuous
    · exact continuous_finsetSum _ fun i _ ↦ continuous_wNormSq' (contDiff_pd hG i).continuous
  · by_contra h
    apply hX
    have h0 := image_eq_zero_of_notMem_tsupport h
    simp only [ladD]
    split_ifs
    · simp [h0, wNormSq]
    · simp [pd_eq_zero_of_notMem h, wNormSq]

/-- `ladN η W j` is nonnegative. -/
theorem ladN_nonneg (η : ℝ) (W : R3 → St5) (j : ℕ) : 0 ≤ ladN η W j :=
  integral_nonneg fun X ↦ mul_nonneg (Real.rpow_pos_of_pos (bracket_pos X) _).le (hd_nonneg W j X)

/-- The iterated Laplacian of `W` at order `k + 1` equals the Laplacian of `lapIter k W`. -/
theorem lapIter_succ' (k : ℕ) (W : R3 → St5) : lapIter (k + 1) W = lap (lapIter k W) :=
  Function.iterate_succ_apply' lap k W

/-- Assume `G` has compact support, `f` is continuous, and `∀ X, X ∉ tsupport G → f X = 0`. Then
`f` is integrable. -/
theorem integrable_of_vanish' {G : R3 → St5} (hGc : HasCompactSupport G) {f : R3 → ℂ}
    (hf : Continuous f) (h0 : ∀ X, X ∉ tsupport G → f X = 0) : Integrable f :=
  hf.integrable_of_hasCompactSupport (hGc.mono' fun X hX ↦ by
    by_contra h; exact hX (h0 X h))

/-- The weighted bound, assembled: `∫ (a₁ d₁ + a₂ d₂ + a₃ d₃) = Σ aᵢ ∫ dᵢ`. -/
theorem integral_three {d1 d2 d3 : R3 → ℝ} (h1 : Integrable d1) (h2 : Integrable d2)
    (h3 : Integrable d3) (a1 a2 a3 : ℝ) :
    ∫ X, (a1 * d1 X + a2 * d2 X + a3 * d3 X) = a1 * (∫ X, d1 X) + a2 * (∫ X, d2 X) +
      a3 * ∫ X, d3 X := by
  rw [integral_add (f := fun X ↦ a1 * d1 X + a2 * d2 X) (g := fun X ↦ a3 * d3 X)
    ((h1.const_mul a1).add (h2.const_mul a2)) (h3.const_mul a3),
    integral_add (f := fun X ↦ a1 * d1 X) (g := fun X ↦ a2 * d2 X) (h1.const_mul a1)
      (h2.const_mul a2), integral_const_mul, integral_const_mul, integral_const_mul]

/-- `N = Re ∫ (−T₁ − T₂)` and a pointwise bound give `N ≤ ∫ bound`. -/
theorem le_of_ibp {N : ℝ} {T1 T2 : R3 → ℂ} {b : R3 → ℝ} (h1 : Integrable T1)
    (h2 : Integrable T2) (hb : Integrable b)
    (hN : N = (-(∫ X, T1 X) - ∫ X, T2 X).re) (hpt : ∀ X, ‖T1 X‖ + ‖T2 X‖ ≤ b X) :
    N ≤ ∫ X, b X := by
  have r1 : ∫ X, (T1 X).re = (∫ X, T1 X).re := integral_re h1
  have r2 : ∫ X, (T2 X).re = (∫ X, T2 X).re := integral_re h2
  rw [hN, Complex.sub_re, Complex.neg_re, ← r1, ← r2, ← integral_neg,
    ← integral_sub (f := fun X ↦ -(T1 X).re) (g := fun X ↦ (T2 X).re) h1.re.neg h2.re]
  refine integral_mono (h1.re.neg.sub h2.re) hb fun X ↦ ?_
  have := hpt X
  have a1 := Complex.abs_re_le_norm (T1 X)
  have a2 := Complex.abs_re_le_norm (T2 X)
  linarith [neg_abs_le (T1 X).re, neg_abs_le (T2 X).re]

/-- An odd-order ladder energy is controlled by its neighboring orders with an adjustable
coefficient on the higher-order term. -/
theorem ladder_odd (η : ℝ) (k : ℕ) : ∃ M : ℝ, 0 ≤ M ∧ ∀ t t' : ℝ, 0 < t → 0 < t' →
    ∀ W : R3 → St5, ContDiff ℝ ∞ W → HasCompactSupport W →
      ladN η W (2 * k + 1) ≤ t / 2 * ladN η W (2 * k + 2) +
        (1 / (2 * t) + 3 * M / (2 * t')) * ladN η W (2 * k) +
          3 * M * t' / 2 * ladN η W (2 * k + 1) := by
  set e : ℝ := 2 * ((2 * k + 1 : ℕ) : ℝ) + η with he
  obtain ⟨M, hM0, hM⟩ := exists_deriv_bracket_rpow e
  refine ⟨M, hM0, fun t t' ht ht' W hW hWc ↦ ?_⟩
  set G := lapIter k W
  have hG : ContDiff ℝ ∞ G := contDiff_lapIter k hW
  have hGc : HasCompactSupport G := hasCompactSupport_lapIter k hWc
  have hd1 : ∀ X, ladD W (2 * k + 1) X = ∑ i : Fin 3, wNormSq (pd i G X) := fun X ↦ by
    rw [ladD, ite_eq_right (Nat.not_even_two_mul_add_one k), show (2 * k + 1) / 2 = k by omega]
  have hd2 : ∀ X, ladD W (2 * k + 2) X = wNormSq (lap G X) := fun X ↦ by
    rw [ladD, ite_eq_left (by exact ⟨k + 1, by ring⟩), show (2 * k + 2) / 2 = k + 1 by omega,
      lapIter_succ']
  have hd0 : ∀ X, ladD W (2 * k) X = wNormSq (G X) := fun X ↦ by
    rw [ladD, ite_eq_left (even_two_mul k), show 2 * k / 2 = k by omega]
  have e1 : (2 * ((2 * k + 2 : ℕ) : ℝ) + η) = e + 2 := by rw [he]; push_cast; ring
  have e0 : (2 * ((2 * k : ℕ) : ℝ) + η) = e - 2 := by rw [he]; push_cast; ring
  have hw := contDiff_bracket_rpow (E := R3) e
  -- `N_j` as the real part of an integral
  have hRe : ladN η W (2 * k + 1) =
      (∫ X, ((bracket X ^ e : ℝ) : ℂ) * ∑ i : Fin 3, wInner (pd i G X) (pd i G X)).re := by
    have hpt : ∀ X, ((bracket X ^ e : ℝ) : ℂ) * ∑ i : Fin 3, wInner (pd i G X) (pd i G X) =
        ((bracket X ^ e * ladD W (2 * k + 1) X : ℝ) : ℂ) := fun X ↦ by
      rw [hd1]; simp only [wInner_self]; push_cast; rfl
    simp only [hpt, integral_complex_ofReal, Complex.ofReal_re]
    rfl
  have hI := integral_wInner_lap hw hG hGc hG
  set T1 : R3 → ℂ := fun X ↦ ((bracket X ^ e : ℝ) : ℂ) * wInner (G X) (lap G X)
  set T2 : R3 → ℂ := fun X ↦
    ∑ i : Fin 3, (fderiv ℝ (fun X ↦ bracket X ^ e) X (e3 i) : ℂ) * wInner (G X) (pd i G X)
  have hz : ∀ X, X ∉ tsupport G → G X = 0 := fun X hX ↦ image_eq_zero_of_notMem_tsupport hX
  have hcw : ContDiff ℝ ∞ fun X ↦ ((bracket X ^ e : ℝ) : ℂ) := Complex.ofRealCLM.contDiff.comp hw
  have iT1 : Integrable T1 := integrable_of_vanish' hGc
    (hcw.mul (contDiff_wInner hG (contDiff_lap hG))).continuous fun X hX ↦ by
      simp [T1, hz X hX, wInner]
  have iT2 : Integrable T2 := integrable_of_vanish' hGc
    (ContDiff.sum fun i _ ↦ (Complex.ofRealCLM.contDiff.comp
      ((hw.fderiv_right (m := ∞) le_rfl).clm_apply contDiff_const)).mul
        (contDiff_wInner hG (contDiff_pd hG i))).continuous fun X hX ↦ by
      simp [T2, hz X hX, wInner]
  have hN : ladN η W (2 * k + 1) = (-(∫ X, T1 X) - ∫ X, T2 X).re := by
    rw [hRe]
    change _ = (-(integral volume T1) - integral volume T2).re
    exact congrArg Complex.re (by linear_combination hI)
  have ib := integral_three (integrable_dens hW hWc (2 * k + 2) (e + 2))
    (integrable_dens hW hWc (2 * k) (e - 2)) (integrable_dens hW hWc (2 * k + 1) e)
    (t / 2) (1 / (2 * t) + 3 * M / (2 * t')) (3 * M * t' / 2)
  refine (le_of_ibp (b := fun X ↦ t / 2 * (bracket X ^ (e + 2) * ladD W (2 * k + 2) X) +
      (1 / (2 * t) + 3 * M / (2 * t')) * (bracket X ^ (e - 2) * ladD W (2 * k) X) +
      3 * M * t' / 2 * (bracket X ^ e * ladD W (2 * k + 1) X)) iT1 iT2
    ((((integrable_dens hW hWc (2 * k + 2) (e + 2)).const_mul (t / 2)).add
    ((integrable_dens hW hWc (2 * k) (e - 2)).const_mul _)).add
      ((integrable_dens hW hWc (2 * k + 1) e).const_mul _)) hN fun X ↦ ?_).trans
    (le_of_eq ?_)
  · -- the pointwise estimate
    have hJ := bracket_pos X
    set J := bracket X
    set E := J ^ e
    have hE : 0 < E := Real.rpow_pos_of_pos hJ _
    have hA := wNormSq_nonneg (G X)
    have hB := wNormSq_nonneg (lap G X)
    have hC := fun i : Fin 3 ↦ wNormSq_nonneg (pd i G X)
    rw [hd2, hd0, hd1, bracket_rpow_add_two, bracket_rpow_sub_two]
    -- `T₁`
    have b1 : ‖T1 X‖ ≤ E * ((t * J ^ 2)⁻¹ * wNormSq (G X) + (t * J ^ 2) * wNormSq (lap G X))
        / 2 := by
      simp only [T1, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      rw [abs_of_pos (Real.rpow_pos_of_pos (bracket_pos X) e)]
      have := norm_wInner_le_amgm (G X) (lap G X) (s := (t * J ^ 2)⁻¹) (by positivity)
      rw [inv_inv] at this
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left this hE.le
    -- `T₂`
    have b2 : ‖T2 X‖ ≤ ∑ i : Fin 3, M * (E / J) *
        ((t' * J)⁻¹ * wNormSq (G X) + (t' * J) * wNormSq (pd i G X)) / 2 := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have h1 := hM X i
      rw [bracket_rpow_sub_one] at h1
      have h2 := norm_wInner_le_amgm (G X) (pd i G X) (s := (t' * J)⁻¹) (by positivity)
      rw [inv_inv] at h2
      rw [mul_div_assoc]
      exact mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
    have hsum : ∑ i : Fin 3, M * (E / J) *
        ((t' * J)⁻¹ * wNormSq (G X) + (t' * J) * wNormSq (pd i G X)) / 2 =
          3 * M / (2 * t') * (E / J ^ 2 * wNormSq (G X)) +
            M * t' / 2 * (E * ∑ i : Fin 3, wNormSq (pd i G X)) := by
      simp only [Fin.sum_univ_three]; field_simp; ring
    have hb1 : E * ((t * J ^ 2)⁻¹ * wNormSq (G X) + (t * J ^ 2) * wNormSq (lap G X)) / 2 =
        t / 2 * (E * J ^ 2 * wNormSq (lap G X)) + 1 / (2 * t) * (E / J ^ 2 * wNormSq (G X)) := by
      field_simp; ring
    have hS : 0 ≤ E * ∑ i : Fin 3, wNormSq (pd i G X) :=
      mul_nonneg hE.le (Finset.sum_nonneg fun i _ ↦ hC i)
    have hMS : M * t' / 2 * (E * ∑ i : Fin 3, wNormSq (pd i G X)) ≤
        3 * M * t' / 2 * (E * ∑ i : Fin 3, wNormSq (pd i G X)) :=
      mul_le_mul_of_nonneg_right (by nlinarith) hS
    rw [hb1] at b1
    rw [hsum] at b2
    linarith
  · rw [ib]
    simp only [ladN, e1, e0, show (2 * ((2 * k + 1 : ℕ) : ℝ) + η) = e from rfl]

/-- An even-order ladder energy is controlled by its neighboring orders with an adjustable
coefficient on the higher-order term. -/
theorem ladder_even (η : ℝ) (k : ℕ) : ∃ M : ℝ, 0 ≤ M ∧ ∀ t t' : ℝ, 0 < t → 0 < t' →
    ∀ W : R3 → St5, ContDiff ℝ ∞ W → HasCompactSupport W →
      ladN η W (2 * k + 2) ≤ t / 2 * ladN η W (2 * k + 3) +
        (1 / (2 * t) + 3 * M / (2 * t')) * ladN η W (2 * k + 1) +
          3 * M * t' / 2 * ladN η W (2 * k + 2) := by
  set e : ℝ := 2 * ((2 * k + 2 : ℕ) : ℝ) + η with he
  obtain ⟨M, hM0, hM⟩ := exists_deriv_bracket_rpow e
  refine ⟨M, hM0, fun t t' ht ht' W hW hWc ↦ ?_⟩
  set H := lapIter k W
  set F := lapIter (k + 1) W
  have hFH : F = lap H := lapIter_succ' k W
  have hH : ContDiff ℝ ∞ H := contDiff_lapIter k hW
  have hF : ContDiff ℝ ∞ F := contDiff_lapIter (k + 1) hW
  have hFc : HasCompactSupport F := hasCompactSupport_lapIter (k + 1) hWc
  have hd2 : ∀ X, ladD W (2 * k + 2) X = wNormSq (F X) := fun X ↦ by
    rw [ladD, ite_eq_left (by exact ⟨k + 1, by ring⟩), show (2 * k + 2) / 2 = k + 1 by omega]
  have hd3 : ∀ X, ladD W (2 * k + 3) X = ∑ i : Fin 3, wNormSq (pd i F X) := fun X ↦ by
    have hne : ¬ Even (2 * k + 3) := by
      rw [show 2 * k + 3 = 2 * (k + 1) + 1 by ring]; exact Nat.not_even_two_mul_add_one _
    rw [ladD, ite_eq_right hne, show (2 * k + 3) / 2 = k + 1 by omega]
  have hd1 : ∀ X, ladD W (2 * k + 1) X = ∑ i : Fin 3, wNormSq (pd i H X) := fun X ↦ by
    rw [ladD, ite_eq_right (Nat.not_even_two_mul_add_one k), show (2 * k + 1) / 2 = k by omega]
  have e3' : (2 * ((2 * k + 3 : ℕ) : ℝ) + η) = e + 2 := by rw [he]; push_cast; ring
  have e1 : (2 * ((2 * k + 1 : ℕ) : ℝ) + η) = e - 2 := by rw [he]; push_cast; ring
  have hw := contDiff_bracket_rpow (E := R3) e
  have hRe : ladN η W (2 * k + 2) =
      (∫ X, ((bracket X ^ e : ℝ) : ℂ) * wInner (F X) (lap H X)).re := by
    have hpt : ∀ X, ((bracket X ^ e : ℝ) : ℂ) * wInner (F X) (lap H X) =
        ((bracket X ^ e * ladD W (2 * k + 2) X : ℝ) : ℂ) := fun X ↦ by
      rw [hd2, ← hFH]; simp only [wInner_self]; push_cast; rfl
    simp only [hpt, integral_complex_ofReal, Complex.ofReal_re]
    rfl
  have hI := integral_wInner_lap hw hF hFc hH
  set T1 : R3 → ℂ := fun X ↦ ((bracket X ^ e : ℝ) : ℂ) * ∑ i : Fin 3, wInner (pd i F X) (pd i H X)
  set T2 : R3 → ℂ := fun X ↦
    ∑ i : Fin 3, (fderiv ℝ (fun X ↦ bracket X ^ e) X (e3 i) : ℂ) * wInner (F X) (pd i H X)
  have hz : ∀ X, X ∉ tsupport F → F X = 0 := fun X hX ↦ image_eq_zero_of_notMem_tsupport hX
  have hcw : ContDiff ℝ ∞ fun X ↦ ((bracket X ^ e : ℝ) : ℂ) := Complex.ofRealCLM.contDiff.comp hw
  have iT1 : Integrable T1 := integrable_of_vanish' hFc
    (hcw.mul (ContDiff.sum fun i _ ↦ contDiff_wInner (contDiff_pd hF i)
      (contDiff_pd hH i))).continuous fun X hX ↦ by
      simp [T1, pd_eq_zero_of_notMem hX, wInner]
  have iT2 : Integrable T2 := integrable_of_vanish' hFc
    (ContDiff.sum fun i _ ↦ (Complex.ofRealCLM.contDiff.comp
      ((hw.fderiv_right (m := ∞) le_rfl).clm_apply contDiff_const)).mul
        (contDiff_wInner hF (contDiff_pd hH i))).continuous fun X hX ↦ by
      simp [T2, hz X hX, wInner]
  have hN : ladN η W (2 * k + 2) = (-(∫ X, T1 X) - ∫ X, T2 X).re := by
    rw [hRe]
    change _ = (-(integral volume T1) - integral volume T2).re
    congr 1
  have ib := integral_three (integrable_dens hW hWc (2 * k + 3) (e + 2))
    (integrable_dens hW hWc (2 * k + 1) (e - 2)) (integrable_dens hW hWc (2 * k + 2) e)
    (t / 2) (1 / (2 * t) + 3 * M / (2 * t')) (3 * M * t' / 2)
  refine (le_of_ibp (b := fun X ↦ t / 2 * (bracket X ^ (e + 2) * ladD W (2 * k + 3) X) +
      (1 / (2 * t) + 3 * M / (2 * t')) * (bracket X ^ (e - 2) * ladD W (2 * k + 1) X) +
      3 * M * t' / 2 * (bracket X ^ e * ladD W (2 * k + 2) X)) iT1 iT2
    ((((integrable_dens hW hWc (2 * k + 3) (e + 2)).const_mul (t / 2)).add
    ((integrable_dens hW hWc (2 * k + 1) (e - 2)).const_mul _)).add
      ((integrable_dens hW hWc (2 * k + 2) e).const_mul _)) hN fun X ↦ ?_).trans
    (le_of_eq ?_)
  · have hJ := bracket_pos X
    set J := bracket X
    set E := J ^ e
    have hE : 0 < E := Real.rpow_pos_of_pos hJ _
    have hA := wNormSq_nonneg (F X)
    have hB := fun i : Fin 3 ↦ wNormSq_nonneg (pd i F X)
    have hC := fun i : Fin 3 ↦ wNormSq_nonneg (pd i H X)
    rw [hd2, hd3, hd1, bracket_rpow_add_two, bracket_rpow_sub_two]
    have b1 : ‖T1 X‖ ≤ ∑ i : Fin 3, E *
        ((t * J ^ 2) * wNormSq (pd i F X) + (t * J ^ 2)⁻¹ * wNormSq (pd i H X)) / 2 := by
      simp only [T1, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      rw [abs_of_pos (Real.rpow_pos_of_pos (bracket_pos X) e)]
      refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) hE.le).trans ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have := norm_wInner_le_amgm (pd i F X) (pd i H X) (s := t * J ^ 2) (by positivity)
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left this hE.le
    have b2 : ‖T2 X‖ ≤ ∑ i : Fin 3, M * (E / J) *
        ((t' * J) * wNormSq (F X) + (t' * J)⁻¹ * wNormSq (pd i H X)) / 2 := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have h1 := hM X i
      rw [bracket_rpow_sub_one] at h1
      have h2 := norm_wInner_le_amgm (F X) (pd i H X) (s := t' * J) (by positivity)
      rw [mul_div_assoc]
      exact mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
    have hs1 : ∑ i : Fin 3, E *
        ((t * J ^ 2) * wNormSq (pd i F X) + (t * J ^ 2)⁻¹ * wNormSq (pd i H X)) / 2 =
          t / 2 * (E * J ^ 2 * ∑ i : Fin 3, wNormSq (pd i F X)) +
            1 / (2 * t) * (E / J ^ 2 * ∑ i : Fin 3, wNormSq (pd i H X)) := by
      simp only [Fin.sum_univ_three]; field_simp; ring
    have hs2 : ∑ i : Fin 3, M * (E / J) *
        ((t' * J) * wNormSq (F X) + (t' * J)⁻¹ * wNormSq (pd i H X)) / 2 =
          3 * M * t' / 2 * (E * wNormSq (F X)) +
            M / (2 * t') * (E / J ^ 2 * ∑ i : Fin 3, wNormSq (pd i H X)) := by
      simp only [Fin.sum_univ_three]; field_simp; ring
    have hS : 0 ≤ E / J ^ 2 * ∑ i : Fin 3, wNormSq (pd i H X) :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ hC i)
    have hMS : M / (2 * t') * (E / J ^ 2 * ∑ i : Fin 3, wNormSq (pd i H X)) ≤
        3 * M / (2 * t') * (E / J ^ 2 * ∑ i : Fin 3, wNormSq (pd i H X)) :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by linarith) (by positivity)) hS
    rw [hs1] at b1
    rw [hs2] at b2
    linarith
  · rw [ib]
    simp only [ladN, e3', e1, show (2 * ((2 * k + 2 : ℕ) : ℝ) + η) = e from rfl]

/-- Absorbing the `N_j` term: `N ≤ (t/2)A + aB + cN`, `c ≤ ½` give `N ≤ tA + 2aB`. -/
theorem absorb {N A B t a c : ℝ} (hc : c ≤ 1 / 2) (hN0 : 0 ≤ N)
    (h : N ≤ t / 2 * A + a * B + c * N) :
    N ≤ t * A + 2 * a * B := by
  nlinarith [mul_le_mul_of_nonneg_right hc hN0]

/-- **One rung of the ladder** (integration by parts): for `j ≥ 1` and `t > 0`,
`N_j ≤ t N_{j+1} + K(t) N_{j−1}`. -/
theorem ladder_step (η : ℝ) (j : ℕ) (hj : 1 ≤ j) (t : ℝ) (ht : 0 < t) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ W : R3 → St5, ContDiff ℝ ∞ W → HasCompactSupport W →
      ladN η W j ≤ t * ladN η W (j + 1) + K * ladN η W (j - 1) := by
  have key : ∀ M : ℝ, 0 ≤ M → ∀ {A B N : ℝ}, 0 ≤ A → 0 ≤ B → 0 ≤ N →
      N ≤ t / 2 * A + (1 / (2 * t) + 3 * M / (2 * (3 * M + 1)⁻¹)) * B +
        3 * M * (3 * M + 1)⁻¹ / 2 * N →
      N ≤ t * A + 2 * (1 / (2 * t) + 3 * M / (2 * (3 * M + 1)⁻¹)) * B := by
    intro M hM A B N _ _ hN h
    refine absorb ?_ hN h
    have : 3 * M * (3 * M + 1)⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one (by positivity)]; linarith
    linarith
  rcases Nat.even_or_odd j with ⟨k, hk⟩ | ⟨k, hk⟩
  · obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    obtain ⟨M, hM0, hM⟩ := ladder_even η k
    refine ⟨2 * (1 / (2 * t) + 3 * M / (2 * (3 * M + 1)⁻¹)), by positivity, fun W hW hWc ↦ ?_⟩
    have h := hM t (3 * M + 1)⁻¹ ht (by positivity) W hW hWc
    have e1 : j = 2 * k + 2 := by omega
    subst e1
    rw [show 2 * k + 2 + 1 = 2 * k + 3 by ring, show 2 * k + 2 - 1 = 2 * k + 1 by omega]
    exact key M hM0 (ladN_nonneg _ _ _) (ladN_nonneg _ _ _) (ladN_nonneg _ _ _)
      (by simpa [mul_assoc] using h)
  · obtain ⟨M, hM0, hM⟩ := ladder_odd η k
    refine ⟨2 * (1 / (2 * t) + 3 * M / (2 * (3 * M + 1)⁻¹)), by positivity, fun W hW hWc ↦ ?_⟩
    have h := hM t (3 * M + 1)⁻¹ ht (by positivity) W hW hWc
    subst hk
    rw [show 2 * k + 1 + 1 = 2 * k + 2 by ring, show 2 * k + 1 - 1 = 2 * k by omega]
    exact key M hM0 (ladN_nonneg _ _ _) (ladN_nonneg _ _ _) (ladN_nonneg _ _ _)
      (by simpa [mul_assoc] using h)

/-- **Interpolation along the ladder**: `N_m ≲ N_0 + N_n` for `m ≤ n`, uniformly. -/
theorem ladder_interp {ι : Type*} (N : ι → ℕ → ℝ) (hN0 : ∀ a j, 0 ≤ N a j) (n : ℕ)
    (hstep : ∀ j, 1 ≤ j → j < n → ∀ t : ℝ, 0 < t → ∃ K : ℝ, 0 ≤ K ∧
      ∀ a, N a j ≤ t * N a (j + 1) + K * N a (j - 1)) :
    ∀ m, m ≤ n → ∃ C : ℝ, 0 ≤ C ∧ ∀ a, N a m ≤ C * (N a 0 + N a n) := by
  -- forward: `N_j ≤ t N_{j+1} + D N_0`
  have fwd : ∀ j, 1 ≤ j → j < n → ∀ t : ℝ, 0 < t → ∃ D : ℝ, 0 ≤ D ∧
      ∀ a, N a j ≤ t * N a (j + 1) + D * N a 0 := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => intro hn t ht; simpa using hstep 1 le_rfl hn t ht
    | succ j hj ih =>
      intro hn t ht
      obtain ⟨K, hK0, hK⟩ := hstep (j + 1) (by omega) hn (t / 2) (by positivity)
      obtain ⟨D, hD0, hD⟩ := ih (by omega) (1 / (2 * (K + 1))) (by positivity)
      refine ⟨2 * K * D, by positivity, fun a ↦ ?_⟩
      have h1 := hK a
      have h2 := hD a
      simp only [Nat.add_sub_cancel] at h1
      have hKs : K * (1 / (2 * (K + 1))) ≤ 1 / 2 := by
        rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      have h3 := mul_le_mul_of_nonneg_left h2 hK0
      have := hN0 a (j + 1 + 1); have := hN0 a (j + 1); have := hN0 a 0
      nlinarith [mul_le_mul_of_nonneg_right hKs (hN0 a (j + 1))]
  -- backward
  have bwd : ∀ d m, m + d = n → ∃ C : ℝ, 0 ≤ C ∧ ∀ a, N a m ≤ C * (N a 0 + N a n) := by
    intro d
    induction d with
    | zero =>
      intro m hm
      rw [add_zero] at hm; subst hm
      exact ⟨1, zero_le_one, fun a ↦ by linarith [hN0 a 0]⟩
    | succ d ih =>
      intro m hm
      rcases Nat.eq_zero_or_pos m with rfl | hm0
      · exact ⟨1, zero_le_one, fun a ↦ by linarith [hN0 a 0, hN0 a n]⟩
      obtain ⟨C, hC0, hC⟩ := ih (m + 1) (by omega)
      obtain ⟨D, hD0, hD⟩ := fwd m hm0 (by omega) 1 one_pos
      refine ⟨C + D, by positivity, fun a ↦ ?_⟩
      have h1 := hD a; have h2 := hC a
      have := hN0 a 0; have := hN0 a n
      nlinarith
  intro m hm
  exact bwd (n - m) m (by omega)

/-! ### Assembly: Lemma 4.5 -/

/-- Assume `W` is smooth, `W` has compact support, and `g` is continuous. Then `fun X ↦ g X *
ladD W j X` is integrable. -/
theorem integrable_mul_hd {W : R3 → St5} (hW : ContDiff ℝ ∞ W) (hWc : HasCompactSupport W)
    (j : ℕ) {g : R3 → ℝ} (hg : Continuous g) : Integrable fun X ↦ g X * ladD W j X := by
  have hG := contDiff_lapIter (j / 2) hW
  have hGc := hasCompactSupport_lapIter (j / 2) hWc
  refine Continuous.integrable_of_hasCompactSupport ?_ (hGc.mono' fun X hX ↦ ?_)
  · refine hg.mul ?_
    unfold ladD; split_ifs
    · exact continuous_wNormSq' hG.continuous
    · exact continuous_finsetSum _ fun i _ ↦ continuous_wNormSq' (contDiff_pd hG i).continuous
  · by_contra h
    apply hX
    have h0 := image_eq_zero_of_notMem_tsupport h
    simp only [ladD]
    split_ifs
    · simp [h0, wNormSq]
    · simp [pd_eq_zero_of_notMem h, wNormSq]

/-- `ladD W 0 X` equals `wNormSq (W X)`. -/
theorem hd_zero (W : R3 → St5) (X : R3) : ladD W 0 X = wNormSq (W X) := by
  simp [ladD, lapIter]

/-- `xNormSq φ η ϖ 0 W` equals `ladN η W 0`. -/
theorem xNormSq_zero_eq (φ : R3 → ℝ) (η ϖ : ℝ) (W : R3 → St5) :
    xNormSq φ η ϖ 0 W = ladN η W 0 := by
  simp only [xNormSq, xInner, l2Inner_self, RCLike.re_to_complex, Complex.ofReal_re, ladN,
    hd_zero, CharP.cast_eq_zero, mul_zero, zero_add]

/-- `topInner φ η r W W` equals `((∫ X, φ X ^ (2 * r) * bracket X ^ η * ladD W r X : ℝ) : ℂ)`. -/
theorem topInner_eq (φ : R3 → ℝ) (η : ℝ) (r : ℕ) (W : R3 → St5) :
    topInner φ η r W W = ((∫ X, φ X ^ (2 * r) * bracket X ^ η * ladD W r X : ℝ) : ℂ) := by
  unfold topInner ladD
  split_ifs
  · simp only [wInner_self, ← Complex.ofReal_mul]
    exact integral_complex_ofReal
  · simp only [wInner_self, ← Complex.ofReal_sum, ← Complex.ofReal_mul]
    exact integral_complex_ofReal

/-- `xNormSq φ η ϖ (r + 1) W` equals `(∫ X, φ X ^ (2 * (r + 1)) * bracket X ^ η * ladD W (r + 1)
X) + ϖ * ladN η W 0`. -/
theorem xNormSq_succ_eq (φ : R3 → ℝ) (η ϖ : ℝ) (r : ℕ) (W : R3 → St5) :
    xNormSq φ η ϖ (r + 1) W =
      (∫ X, φ X ^ (2 * (r + 1)) * bracket X ^ η * ladD W (r + 1) X) + ϖ * ladN η W 0 := by
  have h0 := xNormSq_zero_eq φ η ϖ W
  simp only [xNormSq, xInner, l2Inner_self, RCLike.re_to_complex] at h0 ⊢
  rw [topInner_eq, Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul, h0]

/-- Assume `η1 ≤ η2`, `W` is smooth, and `W` has compact support. Then `ladN η1 W j` is bounded
above by `ladN η2 W j`. -/
theorem ladN_mono {η1 η2 : ℝ} (h : η1 ≤ η2) {W : R3 → St5} (hW : ContDiff ℝ ∞ W)
    (hWc : HasCompactSupport W) (j : ℕ) : ladN η1 W j ≤ ladN η2 W j :=
  integral_mono (integrable_dens hW hWc j _) (integrable_dens hW hWc j _) fun X ↦
    mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le (one_le_bracket X) (by linarith)) (hd_nonneg W j X)

/-- Assume `φ` is continuous, `∀ X, 0 ≤ φ X ∧ φ X ≤ K * bracket X`, `W` is smooth, and `W` has
compact support. Then `∫ X, φ X ^ (2 * r) * bracket X ^ η * ladD W r X` is bounded above by `K ^
(2 * r) * ladN η W r`. -/
theorem top_le_ladN {φ : R3 → ℝ} (hφ : Continuous φ) {K : ℝ}
    (hK : ∀ X, 0 ≤ φ X ∧ φ X ≤ K * bracket X) (η : ℝ) (r : ℕ) {W : R3 → St5}
    (hW : ContDiff ℝ ∞ W) (hWc : HasCompactSupport W) :
    ∫ X, φ X ^ (2 * r) * bracket X ^ η * ladD W r X ≤ K ^ (2 * r) * ladN η W r := by
  rw [ladN, ← integral_const_mul]
  refine integral_mono (integrable_mul_hd hW hWc r ((hφ.pow _).mul (continuous_bracket_rpow η)))
    ((integrable_dens hW hWc r _).const_mul _) fun X ↦ ?_
  have hj := bracket_pos X
  have e : bracket X ^ (2 * (r : ℝ) + η) = bracket X ^ (2 * r) * bracket X ^ η := by
    rw [Real.rpow_add hj, ← Real.rpow_natCast]; push_cast; rfl
  have h1 : φ X ^ (2 * r) ≤ (K * bracket X) ^ (2 * r) := pow_le_pow_left₀ (hK X).1 (hK X).2 _
  have hη := (Real.rpow_pos_of_pos hj η).le
  have hh := hd_nonneg W r X
  simp only [e, mul_pow] at h1 ⊢
  calc φ X ^ (2 * r) * bracket X ^ η * ladD W r X
      ≤ K ^ (2 * r) * bracket X ^ (2 * r) * bracket X ^ η * ladD W r X := by gcongr
    _ = _ := by ring

/-- Assume `φ` is continuous, `0 < c`, `∀ X, c * bracket X ≤ φ X`, `W` is smooth, and `W` has
compact support. Then `c ^ (2 * r) * ladN η W r` is bounded above by `∫ X, φ X ^ (2 * r) * bracket
X ^ η * ladD W r X`. -/
theorem ladN_le_top {φ : R3 → ℝ} (hφ : Continuous φ) {c : ℝ} (hc : 0 < c)
    (hcφ : ∀ X, c * bracket X ≤ φ X) (η : ℝ) (r : ℕ) {W : R3 → St5}
    (hW : ContDiff ℝ ∞ W) (hWc : HasCompactSupport W) :
    c ^ (2 * r) * ladN η W r ≤ ∫ X, φ X ^ (2 * r) * bracket X ^ η * ladD W r X := by
  rw [ladN, ← integral_const_mul]
  refine integral_mono ((integrable_dens hW hWc r _).const_mul _)
    (integrable_mul_hd hW hWc r ((hφ.pow _).mul (continuous_bracket_rpow η))) fun X ↦ ?_
  have hj := bracket_pos X
  have e : bracket X ^ (2 * (r : ℝ) + η) = bracket X ^ (2 * r) * bracket X ^ η := by
    rw [Real.rpow_add hj, ← Real.rpow_natCast]; push_cast; rfl
  have h1 : (c * bracket X) ^ (2 * r) ≤ φ X ^ (2 * r) :=
    pow_le_pow_left₀ (by positivity) (hcφ X) _
  have hη := (Real.rpow_pos_of_pos hj η).le
  have hh := hd_nonneg W r X
  simp only [e, mul_pow] at h1 ⊢
  calc c ^ (2 * r) * (bracket X ^ (2 * r) * bracket X ^ η * ladD W r X)
      = (c ^ (2 * r) * bracket X ^ (2 * r)) * bracket X ^ η * ladD W r X := by ring
    _ ≤ φ X ^ (2 * r) * bracket X ^ η * ladD W r X := by gcongr


/-- **Lemma 4.5** (nestedness): for `n ≥ m` and `a ≥ b`, `‖f‖_{X^m_b} ≲ ‖f‖_{X^n_a}`, hence
`X^n_a ⊂ X^m_b` (on radial fields; any `ϖ`'s; the weight `φ₁ ≍ ⟨X⟩` of Lemma 4.1 is assumed). -/
theorem xNestedness (p q : XPar) (hφ : p.φ1 = q.φ1)
    (hcomp : ∃ c K : ℝ, 0 < c ∧ ∀ X, c * bracket X ≤ p.φ1 X ∧ p.φ1 X ≤ K * bracket X)
    {n m : ℕ} (hnm : m ≤ n) (hab : q.η ≤ p.η) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ W : radialTest,
      xNormSq q.φ1 q.η q.ϖ m W ≤ C * xNormSq p.φ1 p.η p.ϖ n W := by
  obtain ⟨c, K, hc, hcK⟩ := hcomp
  have hφp : ∀ X, 0 ≤ p.φ1 X := fun X ↦ by
    have := (hcK X).1; have := bracket_pos X; nlinarith
  have hp0 := p.ϖ_pos
  have hq0 := q.ϖ_pos
  have hW : ∀ W : radialTest, ContDiff ℝ ∞ (W : R3 → St5) := fun W ↦ W.property.1
  have hWc : ∀ W : radialTest, HasCompactSupport (W : R3 → St5) := fun W ↦ W.property.2.1
  -- `ladN p.η 0 ≤ ‖W‖²_{X^n_p}/ϖ_p` and (for `n ≥ 1`) `c^{2n} ladN p.η n ≤ ‖W‖²_{X^n_p}`
  have hL0 : ∀ W : radialTest, ladN p.η W 0 ≤ (1 + 1 / p.ϖ) * xNormSq p.φ1 p.η p.ϖ n W := by
    intro W
    rcases n with _ | n
    · rw [xNormSq_zero_eq]
      have := ladN_nonneg p.η W 0
      nlinarith [div_pos one_pos hp0]
    · rw [xNormSq_succ_eq]
      have hT : 0 ≤ ∫ X, p.φ1 X ^ (2 * (n + 1)) * bracket X ^ p.η * ladD W (n + 1) X :=
        integral_nonneg fun X ↦ mul_nonneg (mul_nonneg (pow_nonneg (hφp X) _)
          (Real.rpow_pos_of_pos (bracket_pos X) _).le) (hd_nonneg _ _ _)
      have := ladN_nonneg p.η W 0
      have h1 : ladN p.η W 0 = 1 / p.ϖ * (p.ϖ * ladN p.η W 0) := by field_simp
      nlinarith [div_pos one_pos hp0]
  rcases m with _ | m
  · refine ⟨1 + 1 / p.ϖ, by positivity, fun W ↦ ?_⟩
    rw [xNormSq_zero_eq]
    exact (ladN_mono hab (hW W) (hWc W) 0).trans (hL0 W)
  obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  have hLn : ∀ W : radialTest, c ^ (2 * (n + 1)) * ladN p.η W (n + 1) ≤
      xNormSq p.φ1 p.η p.ϖ (n + 1) W := fun W ↦ by
    rw [xNormSq_succ_eq]
    have := ladN_le_top p.continuous_φ1 hc (fun X ↦ (hcK X).1) p.η (n + 1) (hW W) (hWc W)
    have := ladN_nonneg p.η W 0
    nlinarith
  obtain ⟨Cm, hCm0, hCm⟩ := ladder_interp (ι := radialTest) (fun W j ↦ ladN q.η W j)
    (fun W j ↦ ladN_nonneg _ _ _) (n + 1)
    (fun j hj _ t ht ↦ by
      obtain ⟨Kt, hKt, h⟩ := ladder_step q.η j hj t ht
      exact ⟨Kt, hKt, fun W ↦ h W (hW W) (hWc W)⟩) (m + 1) hnm
  have hcn : 0 < c ^ (2 * (n + 1)) := by positivity
  have hKm : 0 ≤ K ^ (2 * (m + 1)) := by
    rw [pow_mul]; positivity
  set A := K ^ (2 * (m + 1)) * Cm + q.ϖ
  have hA : 0 ≤ A := add_nonneg (mul_nonneg hKm hCm0) hq0.le
  refine ⟨A * ((1 + 1 / p.ϖ) + 1 / c ^ (2 * (n + 1))), mul_nonneg hA (by positivity),
    fun W ↦ ?_⟩
  rw [xNormSq_succ_eq, ← hφ]
  have t1 := top_le_ladN p.continuous_φ1 (fun X ↦ ⟨hφp X, (hcK X).2⟩) q.η (m + 1) (hW W) (hWc W)
  have t2 := hCm W
  have m0 := ladN_mono hab (hW W) (hWc W) 0
  have mn := ladN_mono hab (hW W) (hWc W) (n + 1)
  have l0 := hL0 W
  have ln := hLn W
  have hq0' := ladN_nonneg q.η W 0
  have hqn := ladN_nonneg q.η W (n + 1)
  have hX := xNormSq_succ_eq p.φ1 p.η p.ϖ n W
  have hXn : 0 ≤ xNormSq p.φ1 p.η p.ϖ (n + 1) W := by
    have := ladN_nonneg p.η W (n + 1)
    nlinarith
  -- chain the estimates
  have s1 : (∫ X, p.φ1 X ^ (2 * (m + 1)) * bracket X ^ q.η * ladD W (m + 1) X) +
      q.ϖ * ladN q.η W 0 ≤ A * (ladN q.η W 0 + ladN q.η W (n + 1)) := by
    have := mul_le_mul_of_nonneg_left t2 hKm
    nlinarith
  have s2 : ladN q.η W 0 + ladN q.η W (n + 1) ≤
      ((1 + 1 / p.ϖ) + 1 / c ^ (2 * (n + 1))) * xNormSq p.φ1 p.η p.ϖ (n + 1) W := by
    have h3 : ladN p.η W (n + 1) ≤ 1 / c ^ (2 * (n + 1)) * xNormSq p.φ1 p.η p.ϖ (n + 1) W := by
      rw [one_div_mul_eq_div, le_div_iff₀ hcn]; linarith
    rw [add_mul]
    linarith
  calc _ ≤ A * (ladN q.η W 0 + ladN q.η W (n + 1)) := s1
    _ ≤ A * (((1 + 1 / p.ϖ) + 1 / c ^ (2 * (n + 1))) * xNormSq p.φ1 p.η p.ϖ (n + 1) W) :=
        mul_le_mul_of_nonneg_left s2 hA
    _ = _ := by ring

/-- The continuous inclusion `X^n_{ℂ,a} → X^m_{ℂ,b}` given a norm bound on radial test fields
(Lemma 4.5): the extension of the identity. -/
def incl (p q : XPar) (n m : ℕ) (h : ∃ C : ℝ, 0 ≤ C ∧ ∀ W : radialTest,
    xNormSq q.φ1 q.η q.ϖ m W ≤ C * xNormSq p.φ1 p.η p.ϖ n W) : XC p n →L[ℂ] XC q m :=
  let f : PreX p n →ₗ[ℂ] XC q m :=
    { toFun := fun W ↦ ofRad (show radialTest from W)
      map_add' := fun V W ↦ (ofRadL q m).map_add (show radialTest from V) W
      map_smul' := fun c W ↦ (ofRadL q m).map_smul c (show radialTest from W) }
  (f.mkContinuous (√h.choose) fun W ↦ by
    have h1 := h.choose_spec.2 (show radialTest from W)
    have h2 : ‖W‖ ^ 2 = xNormSq p.φ1 p.η p.ϖ n (show radialTest from W) := by
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ)]
      rfl
    have h3 : ‖f W‖ ^ 2 = xNormSq q.φ1 q.η q.ϖ m (show radialTest from W) := norm_ofRad_sq _
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
    rw [h3, mul_pow, Real.sq_sqrt h.choose_spec.1, h2]
    exact h1).extend UniformSpace.Completion.toComplL

/-- If `∃ C : ℝ, 0 ≤ C ∧ ∀ W : radialTest, xNormSq q.φ1 q.η q.ϖ m W ≤ C * xNormSq p.φ1 p.η p.ϖ n
W`, then `incl p q n m h (ofRad W)` equals `ofRad W`. -/
theorem incl_ofRad (p q : XPar) (n m : ℕ) (h : ∃ C : ℝ, 0 ≤ C ∧ ∀ W : radialTest,
    xNormSq q.φ1 q.η q.ϖ m W ≤ C * xNormSq p.φ1 p.η p.ϖ n W) (W : radialTest) :
    incl p q n m h (ofRad W) = ofRad W :=
  ContinuousLinearMap.extend_eq _ UniformSpace.Completion.denseRange_coe
    (UniformSpace.Completion.isUniformInducing_coe _) _

/-- The closed subspace of `X^n_{ℂ,η}` of fields supported in `B(0, R)`. -/
def supportedIn (p : XPar) (n : ℕ) (R : ℝ) : Submodule ℂ (XC p n) :=
  (Submodule.span ℂ (ofRad '' {W : radialTest | tsupport (W : R3 → St5) ⊆
    Metric.closedBall 0 R})).topologicalClosure

/-- The closed subspace of `X^n_{ℂ,η}` of fields vanishing on `B(0, R)`. -/
def supportedOut (p : XPar) (n : ℕ) (R : ℝ) : Submodule ℂ (XC p n) :=
  (Submodule.span ℂ (ofRad '' {W : radialTest | ∀ X, ‖X‖ < R → (W : R3 → St5) X = 0}))
    |>.topologicalClosure

/-- The parameters `(φ₁, η, ϖ)` of `X^n_η` for the weight of Lemma 4.1. -/
def Phi1Weight.par {P : ImplodingProfile} {χ : R3 → ℝ} (w : Phi1Weight P χ) (η ϖ : ℝ)
    (hϖ : 0 < ϖ) : XPar :=
  ⟨w.field, w.contDiff_field'.continuous, η, ϖ, hϖ⟩

/-! ### Operators on `X^n_{ℂ,η}` -/

/-- If `V` is differentiable and `W` is differentiable, then `opE bg s` preserves addition. -/
theorem opE_add (bg : Background) (s : ℝ) {V W : R3 → St5} (hV : Differentiable ℝ V)
    (hW : Differentiable ℝ W) : opE bg s (V + W) = opE bg s V + opE bg s W := by
  funext X
  simp only [opE, pd_add hV hW, Pi.add_apply,
    map_add, Finset.sum_add_distrib]
  abel

/-- If `W` is differentiable, then `opE bg s` preserves scalar multiplication. -/
theorem opE_smul (bg : Background) (s : ℝ) {W : R3 → St5} (hW : Differentiable ℝ W) (c : ℂ) :
    opE bg s (c • W) = c • opE bg s W := by
  funext X
  simp only [opE, pd_smul hW, Pi.smul_apply, map_smul, Finset.smul_sum,
    smul_add, smul_neg]

/-- A first-order operator `opE bg s` preserving radial test fields, as a linear map on them. -/
def opRad (bg : Background) (s : ℝ) (h : ∀ W ∈ radialTest, opE bg s W ∈ radialTest) :
    radialTest →ₗ[ℂ] radialTest where
  toFun W := ⟨opE bg s W, h W W.property⟩
  map_add' V W := Subtype.ext
    (opE_add bg s (V.property.1.differentiable (by simp)) (W.property.1.differentiable (by simp)))
  map_smul' c W := Subtype.ext (opE_smul bg s (W.property.1.differentiable (by simp)) c)

/-- A linear map of radial test fields as a densely defined operator on `X^n_{ℂ,η}` (domain: the
radial test fields). -/
def preOpX (p : XPar) (n : ℕ) (T : radialTest →ₗ[ℂ] radialTest) : XC p n →ₗ.[ℂ] XC p n :=
  ⟨LinearMap.range (ofRadL p n),
    (ofRadL p n ∘ₗ T) ∘ₗ
      (LinearEquiv.ofInjective (ofRadL p n) (ofRadL_injective p n)).symm.toLinearMap⟩

/-- `preOpX p n T ⟨ofRad W, ⟨W, rfl⟩⟩` equals `ofRad (T W)`. -/
theorem preOpX_apply (p : XPar) (n : ℕ) (T : radialTest →ₗ[ℂ] radialTest) (W : radialTest) :
    preOpX p n T ⟨ofRad W, ⟨W, rfl⟩⟩ = ofRad (T W) := by
  have h : (LinearEquiv.ofInjective (ofRadL p n) (ofRadL_injective p n)).symm
      ⟨ofRad W, ⟨W, rfl⟩⟩ = W := by
    rw [LinearEquiv.symm_apply_eq]
    ext1
    rw [LinearEquiv.ofInjective_apply]
    rfl
  change ofRadL p n (T ((LinearEquiv.ofInjective (ofRadL p n)
    (ofRadL_injective p n)).symm ⟨ofRad W, ⟨W, rfl⟩⟩)) = _
  rw [h]
  rfl

variable (P : ImplodingProfile)

/-- `L_{E,s}` on radial test fields (for `R₀ ≥ 0`, the range of `LEs_mem_radialTest`). -/
def LEsRad {χ : R3 → ℝ} (hχ : IsRadialCutoff χ) {R0 : ℝ} (hR0 : 0 ≤ R0) (s : ℝ) :
    radialTest →ₗ[ℂ] radialTest :=
  opRad (P.modBg χ R0) s fun _ hW ↦ LEs_mem_radialTest P hχ hR0 s hW

/-- `L_E` on radial test fields. -/
def LERad : radialTest →ₗ[ℂ] radialTest :=
  opRad (limBg P) 0 fun _ hW ↦ LE_mem_radialTest P hW

end LinearStability

end FluidEquations.CompressibleEuler.Implosion

end
