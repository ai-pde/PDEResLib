import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Calculus.UniformLimitsDeriv

/-!
# Stone's theorem for skew-symmetric operators on a real Hilbert space

Let `E` be a real Hilbert space, `D ⊆ E` a submodule and `A : D →ₗ[ℝ] E` a linear operator which
is **skew-symmetric** (`⟪A z, w⟫ = -⟪z, A w⟫` for `z, w ∈ D`) and satisfies the **range
condition** `Ran (λ - A) = E` for every `λ ≠ 0` (this is `Ran (λ ∓ A) = E` for all `λ > 0`; it is
what the Lax–Milgram step of the semigroup method for the wave equation provides, see
`WaveSemigroup.exists_wave_resolvent`). Then `A` generates a strongly continuous one-parameter
group of isometries `S : ℝ → E →L[ℝ] E` (`IsSkewSymmetric.exists_isIsometryGroup_isGeneratedBy`):

* `S 0 = 1`, `S (s + t) = S s * S t`, `‖S t z‖ = ‖z‖`, `t ↦ S t z` continuous (`IsIsometryGroup`);
* for `z ∈ D`: `S t z ∈ D`, `A (S t z) = S t (A z)` and `HasDerivAt (fun t ↦ S t z) (S t (A z)) t`
  (`IsGeneratedBy`).

## Proof (Yosida-type approximation by bounded skew-adjoint operators)

* For `λ ≠ 0` the operator `λ - A : D → E` is bijective with `|λ| ‖z‖ ≤ ‖(λ - A) z‖` (because
  `⟪A z, z⟫ = 0`), so the resolvent `R λ = (λ - A)⁻¹ : E →L[ℝ] E` exists with `‖λ R λ‖ ≤ 1`
  (`resolvent`). Resolvents commute (`resolvent_identity`, `commute_resolvent`) and
  `(R λ)* = -R (-λ)` (`inner_resolvent`).
* `D` is dense: `D^⊥ = 0` (`dense_domain`), hence `μ R μ y → y` as `|μ| → ∞`
  (`tendsto_smul_resolvent`).
* The bounded operators `B n = ((n+1)²/2) (R (n+1) + R (-(n+1)))` are skew-adjoint
  (`yosida_skewAdjoint`), commute with each other and with all resolvents, and `B n z → A z` for
  `z ∈ D` (`tendsto_yosida`).
* For a bounded skew-adjoint `K`, `exp (t • K)` is an isometry group (`norm_exp_smul_apply`,
  `exp_smul_add`) with `‖exp (t • K) z - z‖ ≤ |t| ‖K z‖`; for commuting skew-adjoint `K, L`,
  `‖exp (t • K) z - exp (t • L) z‖ ≤ |t| ‖K z - L z‖` (`norm_exp_smul_sub_exp_smul_le`).
* Hence `U n t = exp (t • B n)` converges strongly (Cauchy on `D`, then on `E` by density and the
  uniform bound `‖U n t‖ ≤ 1`), locally uniformly in `t`; the limit `S t` is the required group,
  the derivative identity follows from `hasDerivAt_of_tendstoLocallyUniformlyOn`, and the
  invariance of `D` from the commutation of `S t` with the resolvent `R 1`.
-/

open NormedSpace Filter Topology
open scoped InnerProductSpace

namespace StoneTheorem

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-! ### Bounded skew-adjoint operators and their exponential groups -/

/-- A bounded operator `K` is skew-adjoint: `⟪K x, y⟫ = -⟪x, K y⟫`. -/
def IsSkewAdjointCLM (K : E →L[ℝ] E) : Prop := ∀ x y : E, ⟪K x, y⟫_ℝ = -⟪x, K y⟫_ℝ

namespace IsSkewAdjointCLM

variable {K L : E →L[ℝ] E}

/-- A skew-adjoint operator satisfies `⟪K x, x⟫ = 0`. -/
theorem inner_self (hK : IsSkewAdjointCLM K) (x : E) : ⟪K x, x⟫_ℝ = 0 := by
  have h1 := hK x x
  have h2 : ⟪x, K x⟫_ℝ = ⟪K x, x⟫_ℝ := real_inner_comm _ _
  linarith

/-- The sum of two skew-adjoint operators is skew-adjoint. -/
theorem add (hK : IsSkewAdjointCLM K) (hL : IsSkewAdjointCLM L) : IsSkewAdjointCLM (K + L) := by
  intro x y
  simp only [add_apply, inner_add_left, inner_add_right, hK x y, hL x y]
  ring

/-- The negative of a skew-adjoint operator is skew-adjoint. -/
theorem neg (hK : IsSkewAdjointCLM K) : IsSkewAdjointCLM (-K) := by
  intro x y
  simp only [neg_apply, inner_neg_left, inner_neg_right, hK x y]

/-- The difference of two skew-adjoint operators is skew-adjoint. -/
theorem sub (hK : IsSkewAdjointCLM K) (hL : IsSkewAdjointCLM L) : IsSkewAdjointCLM (K - L) := by
  rw [sub_eq_add_neg]; exact hK.add hL.neg

/-- A real multiple of a skew-adjoint operator is skew-adjoint. -/
theorem smul (hK : IsSkewAdjointCLM K) (c : ℝ) : IsSkewAdjointCLM (c • K) := by
  intro x y
  simp only [smul_apply, inner_smul_left, inner_smul_right, hK x y,
    RCLike.conj_to_real]
  ring

end IsSkewAdjointCLM

/-- The exponential at time `0` is the identity. -/
theorem exp_zero_smul (K : E →L[ℝ] E) : exp ((0 : ℝ) • K) = 1 := by
  rw [zero_smul, exp_zero]

/-- `K` commutes with `exp (t • K)`: `exp (t • K) (K z) = K (exp (t • K) z)`. -/
theorem exp_smul_apply_apply (K : E →L[ℝ] E) (t : ℝ) (z : E) :
    exp (t • K) (K z) = K (exp (t • K) z) := by
  have h : exp (t • K) * K = K * exp (t • K) :=
    (((Commute.refl K).smul_right t).exp_right).symm
  change (exp (t • K) * K) z = (K * exp (t • K)) z
  rw [h]

variable [CompleteSpace E]

/-- The algebra of bounded operators as a normed `ℚ`-algebra (needed by
`NormedSpace.exp_add_of_commute`). -/
local instance : NormedAlgebra ℚ (E →L[ℝ] E) := NormedAlgebra.restrictScalars ℚ ℝ _

/-- Derivative of the orbit `t ↦ exp (t • K) z`. -/
theorem hasDerivAt_exp_smul_apply (K : E →L[ℝ] E) (z : E) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ exp (s • K) z) (exp (t • K) (K z)) t := by
  have h := (hasDerivAt_exp_smul_const K t).clm_apply (hasDerivAt_const t z)
  simpa using h

/-- The orbits of the exponential group are continuous. -/
theorem continuous_exp_smul_apply (K : E →L[ℝ] E) (z : E) :
    Continuous fun s : ℝ ↦ exp (s • K) z :=
  (differentiable_exp_smul_const ℝ K).continuous.clm_apply continuous_const

/-- The group law `exp ((s + t) • K) = exp (s • K) * exp (t • K)`. -/
theorem exp_smul_add (K : E →L[ℝ] E) (s t : ℝ) :
    exp ((s + t) • K) = exp (s • K) * exp (t • K) := by
  rw [add_smul]
  exact exp_add_of_commute (((Commute.refl K).smul_left s).smul_right t)

namespace IsSkewAdjointCLM

variable {K L : E →L[ℝ] E}

/-- `exp (t • K)` is an isometry for skew-adjoint `K`. -/
theorem norm_exp_smul_apply (hK : IsSkewAdjointCLM K) (t : ℝ) (z : E) :
    ‖exp (t • K) z‖ = ‖z‖ := by
  have hf : ∀ s : ℝ, HasDerivAt (fun s : ℝ ↦ ⟪exp (s • K) z, exp (s • K) z⟫_ℝ) 0 s := by
    intro s
    have h := (hasDerivAt_exp_smul_apply K z s).inner ℝ (hasDerivAt_exp_smul_apply K z s)
    refine h.congr_deriv ?_
    rw [exp_smul_apply_apply, hK.inner_self, real_inner_comm, hK.inner_self, add_zero]
  have hconst := is_const_of_deriv_eq_zero (fun s ↦ (hf s).differentiableAt)
    (fun s ↦ (hf s).deriv) t 0
  simp only [exp_zero_smul, one_apply_eq_self, real_inner_self_eq_norm_sq] at hconst
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 hconst

/-- If `K` is skew-adjoint, then the norm of `exp (t • K)` is bounded above by `1`. -/
theorem opNorm_exp_smul_le (hK : IsSkewAdjointCLM K) (t : ℝ) : ‖exp (t • K)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ by
    rw [hK.norm_exp_smul_apply, one_mul]

/-- Lipschitz bound `‖exp (t • K) z - z‖ ≤ |t| ‖K z‖`. -/
theorem norm_exp_smul_sub_le (hK : IsSkewAdjointCLM K) (t : ℝ) (z : E) :
    ‖exp (t • K) z - z‖ ≤ |t| * ‖K z‖ := by
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun s : ℝ ↦ exp (s • K) z)
    (f' := fun s : ℝ ↦ exp (s • K) (K z)) (s := Set.univ) (C := ‖K z‖) (x := 0) (y := t)
    (fun s _ ↦ (hasDerivAt_exp_smul_apply K z s).hasDerivWithinAt)
    (fun s _ ↦ (hK.norm_exp_smul_apply s (K z)).le) convex_univ (Set.mem_univ _) (Set.mem_univ _)
  simpa [exp_zero_smul, Real.norm_eq_abs, mul_comm] using h

/-- For commuting skew-adjoint `K`, `L`: `‖exp (t • K) z - exp (t • L) z‖ ≤ |t| ‖K z - L z‖`. -/
theorem norm_exp_smul_sub_exp_smul_le (hK : IsSkewAdjointCLM K) (hL : IsSkewAdjointCLM L)
    (hKL : Commute K L) (t : ℝ) (z : E) :
    ‖exp (t • K) z - exp (t • L) z‖ ≤ |t| * ‖K z - L z‖ := by
  have hsub : IsSkewAdjointCLM (K - L) := hK.sub hL
  have hc : Commute (t • L) (t • (K - L)) :=
    ((hKL.symm.sub_right (Commute.refl L)).smul_left t).smul_right t
  have h1 : exp (t • K) = exp (t • L) * exp (t • (K - L)) := by
    rw [← exp_add_of_commute hc, ← smul_add, add_sub_cancel]
  calc ‖exp (t • K) z - exp (t • L) z‖
      = ‖exp (t • L) (exp (t • (K - L)) z - z)‖ := by
        rw [h1, map_sub]; rfl
    _ = ‖exp (t • (K - L)) z - z‖ := hL.norm_exp_smul_apply _ _
    _ ≤ |t| * ‖(K - L) z‖ := hsub.norm_exp_smul_sub_le _ _
    _ = |t| * ‖K z - L z‖ := by rw [sub_apply]

end IsSkewAdjointCLM

/-! ### Strong limits of uniformly bounded operator sequences -/

omit [CompleteSpace E] in
/-- Strong convergence of a uniformly bounded family on a dense set extends to the whole space. -/
theorem tendsto_apply_of_dense {ι : Type*} {l : Filter ι} {T : ι → E →L[ℝ] E} {T' : E →L[ℝ] E}
    {C : ℝ} (hT : ∀ i, ‖T i‖ ≤ C) (hT' : ‖T'‖ ≤ C) {s : Set E} (hs : Dense s)
    (h : ∀ z ∈ s, Tendsto (fun i ↦ T i z) l (𝓝 (T' z))) (y : E) :
    Tendsto (fun i ↦ T i y) l (𝓝 (T' y)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hC : 0 ≤ C := (norm_nonneg _).trans hT'
  have hδ : 0 < ε / (4 * (C + 1)) := by positivity
  obtain ⟨w, hw, hyw⟩ := hs.exists_dist_lt y hδ
  rw [dist_eq_norm] at hyw
  have hev := Metric.tendsto_nhds.1 (h w hw) (ε / 2) (by positivity)
  filter_upwards [hev] with i hi
  rw [dist_eq_norm] at hi ⊢
  have e1 : ‖T i (y - w)‖ ≤ C * ‖y - w‖ := (T i).le_of_opNorm_le (hT i) _
  have e2 : ‖T' (w - y)‖ ≤ C * ‖w - y‖ := T'.le_of_opNorm_le hT' _
  rw [norm_sub_rev] at e2
  have hC1 : C * ‖y - w‖ ≤ (C + 1) * ‖y - w‖ := by nlinarith [norm_nonneg (y - w)]
  have hC2 : (C + 1) * ‖y - w‖ < ε / 4 := by
    rw [lt_div_iff₀ (by positivity : (0:ℝ) < 4 * (C + 1))] at hyw
    linarith
  calc ‖T i y - T' y‖ = ‖T i (y - w) + (T i w - T' w) + T' (w - y)‖ := by
        congr 1; simp only [map_sub]; abel
    _ ≤ ‖T i (y - w)‖ + ‖T i w - T' w‖ + ‖T' (w - y)‖ := norm_add₃_le
    _ < ε := by linarith

omit [CompleteSpace E] in
/-- A pointwise Cauchy, uniformly bounded sequence on a dense set is pointwise Cauchy on the
whole space. -/
theorem cauchySeq_apply_of_dense {T : ℕ → E →L[ℝ] E} {C : ℝ} (hT : ∀ n, ‖T n‖ ≤ C) {s : Set E}
    (hs : Dense s) (h : ∀ z ∈ s, CauchySeq fun n ↦ T n z) (y : E) :
    CauchySeq fun n ↦ T n y := by
  rw [Metric.cauchySeq_iff]
  intro ε hε
  have hC : 0 ≤ C := (norm_nonneg _).trans (hT 0)
  have hδ : 0 < ε / (4 * (C + 1)) := by positivity
  obtain ⟨w, hw, hyw⟩ := hs.exists_dist_lt y hδ
  rw [dist_eq_norm] at hyw
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 (h w hw) (ε / 2) (by positivity)
  refine ⟨N, fun m hm n hn ↦ ?_⟩
  have hi := hN m hm n hn
  rw [dist_eq_norm] at hi ⊢
  have e1 : ‖T m (y - w)‖ ≤ C * ‖y - w‖ := (T m).le_of_opNorm_le (hT m) _
  have e2 : ‖T n (w - y)‖ ≤ C * ‖w - y‖ := (T n).le_of_opNorm_le (hT n) _
  rw [norm_sub_rev] at e2
  have hC1 : C * ‖y - w‖ ≤ (C + 1) * ‖y - w‖ := by nlinarith [norm_nonneg (y - w)]
  have hC2 : (C + 1) * ‖y - w‖ < ε / 4 := by
    rw [lt_div_iff₀ (by positivity : (0:ℝ) < 4 * (C + 1))] at hyw
    linarith
  calc ‖T m y - T n y‖ = ‖T m (y - w) + (T m w - T n w) + T n (w - y)‖ := by
        congr 1; simp only [map_sub]; abel
    _ ≤ ‖T m (y - w)‖ + ‖T m w - T n w‖ + ‖T n (w - y)‖ := norm_add₃_le
    _ < ε := by linarith

/-- The strong limit of a pointwise Cauchy, uniformly bounded sequence of operators is a bounded
operator. -/
theorem exists_strongLimit {T : ℕ → E →L[ℝ] E} {C : ℝ} (hT : ∀ n, ‖T n‖ ≤ C)
    (h : ∀ y, CauchySeq fun n ↦ T n y) :
    ∃ T' : E →L[ℝ] E, ∀ y, Tendsto (fun n ↦ T n y) atTop (𝓝 (T' y)) := by
  have hL : ∀ y, Tendsto (fun n ↦ T n y) atTop (𝓝 (limUnder atTop fun n ↦ T n y)) :=
    fun y ↦ (h y).tendsto_limUnder
  let L : E →ₗ[ℝ] E :=
    { toFun := fun y ↦ limUnder atTop fun n ↦ T n y
      map_add' := fun y y' ↦ by
        refine tendsto_nhds_unique (hL (y + y')) ?_
        simpa only [map_add] using (hL y).add (hL y')
      map_smul' := fun c y ↦ by
        refine tendsto_nhds_unique (hL (c • y)) ?_
        simpa only [map_smul, RingHom.id_apply] using (hL y).const_smul c }
  have hC : 0 ≤ C := (norm_nonneg _).trans (hT 0)
  refine ⟨L.mkContinuous C fun y ↦ ?_, fun y ↦ hL y⟩
  exact le_of_tendsto (hL y).norm
    (Eventually.of_forall fun n ↦ (T n).le_of_opNorm_le (hT n) y)

/-! ### Skew-symmetric operators with the range condition: resolvents -/

section Unbounded

variable {D : Submodule ℝ E}

omit [CompleteSpace E] in
/-- `A : D →ₗ[ℝ] E` is skew-symmetric: `⟪A z, w⟫ = -⟪z, A w⟫` for `z, w ∈ D`. -/
def IsSkewSymmetric (A : D →ₗ[ℝ] E) : Prop :=
  ∀ z w : D, ⟪A z, (w : E)⟫_ℝ = -⟪(z : E), A w⟫_ℝ

omit [CompleteSpace E] in
/-- The range condition `Ran (λ - A) = E` for every `λ ≠ 0`. -/
def HasResolventRange (A : D →ₗ[ℝ] E) : Prop :=
  ∀ lam : ℝ, lam ≠ 0 → ∀ y : E, ∃ z : D, lam • (z : E) - A z = y

variable {A : D →ₗ[ℝ] E}

omit [CompleteSpace E] in
/-- A skew-symmetric operator satisfies `⟪A z, z⟫ = 0` on its domain. -/
theorem IsSkewSymmetric.inner_self (hA : IsSkewSymmetric A) (z : D) : ⟪A z, (z : E)⟫_ℝ = 0 := by
  have h1 := hA z z
  have h2 : ⟪(z : E), A z⟫_ℝ = ⟪A z, (z : E)⟫_ℝ := real_inner_comm _ _
  linarith

omit [CompleteSpace E] in
/-- A skew-symmetric operator satisfies `⟪z, A z⟫ = 0` on its domain. -/
theorem IsSkewSymmetric.inner_self' (hA : IsSkewSymmetric A) (z : D) : ⟪(z : E), A z⟫_ℝ = 0 := by
  rw [real_inner_comm]; exact hA.inner_self z

omit [CompleteSpace E] in
/-- The operator `λ - A : D →ₗ[ℝ] E`. -/
def shift (A : D →ₗ[ℝ] E) (lam : ℝ) : D →ₗ[ℝ] E := lam • D.subtype - A

omit [CompleteSpace E] in
/-- Formula for the shifted operator `λ - A`. -/
theorem shift_apply (lam : ℝ) (z : D) : shift A lam z = lam • (z : E) - A z := by
  simp [shift]

omit [CompleteSpace E] in
/-- `|λ| ‖z‖ ≤ ‖(λ - A) z‖` for skew-symmetric `A`. -/
theorem norm_shift_apply_ge (hA : IsSkewSymmetric A) (lam : ℝ) (z : D) :
    |lam| * ‖(z : E)‖ ≤ ‖shift A lam z‖ := by
  have h1 : ⟪shift A lam z, (z : E)⟫_ℝ = lam * (‖(z : E)‖ * ‖(z : E)‖) := by
    rw [shift_apply, inner_sub_left, inner_smul_left, hA.inner_self,
      real_inner_self_eq_norm_mul_norm]
    simp
  have h2 : |⟪shift A lam z, (z : E)⟫_ℝ| ≤ ‖shift A lam z‖ * ‖(z : E)‖ := abs_real_inner_le_norm _ _
  have hnn : 0 ≤ ‖(z : E)‖ * ‖(z : E)‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  rw [h1, abs_mul, abs_of_nonneg hnn, ← mul_assoc] at h2
  rcases (norm_nonneg (z : E)).eq_or_lt with h0 | h0
  · rw [← h0, mul_zero]; exact norm_nonneg _
  · exact le_of_mul_le_mul_right h2 h0

omit [CompleteSpace E] in
/-- For a skew-symmetric `A` and `λ ≠ 0`, the operator `λ - A` is injective. -/
theorem shift_injective (hA : IsSkewSymmetric A) {lam : ℝ} (hlam : lam ≠ 0) :
    Function.Injective (shift A lam) := by
  intro z w h
  have h0 : shift A lam (z - w) = 0 := by rw [map_sub, h, sub_self]
  have := norm_shift_apply_ge hA lam (z - w)
  rw [h0, norm_zero] at this
  have hpos : 0 < |lam| := abs_pos.mpr hlam
  have : ‖((z - w : D) : E)‖ = 0 := by
    have hnn := norm_nonneg ((z - w : D) : E)
    nlinarith
  have : ((z - w : D) : E) = 0 := norm_eq_zero.mp this
  exact sub_eq_zero.mp (Subtype.ext this)

omit [CompleteSpace E] in
/-- Under the range condition, `λ - A` is bijective for `λ ≠ 0`. -/
theorem shift_bijective (hA : IsSkewSymmetric A) (hR : HasResolventRange A) {lam : ℝ}
    (hlam : lam ≠ 0) : Function.Bijective (shift A lam) :=
  ⟨shift_injective hA hlam, fun y ↦ by
    obtain ⟨z, hz⟩ := hR lam hlam y
    exact ⟨z, by rw [shift_apply]; exact hz⟩⟩

omit [CompleteSpace E] in
/-- The resolvent `(λ - A)⁻¹ : E → D` as a linear map. -/
def resolventD (hA : IsSkewSymmetric A) (hR : HasResolventRange A) (lam : ℝ) (hlam : lam ≠ 0) :
    E →ₗ[ℝ] D :=
  (LinearEquiv.ofBijective (shift A lam) (shift_bijective hA hR hlam)).symm.toLinearMap

variable (hA : IsSkewSymmetric A) (hR : HasResolventRange A)
include hA hR

omit [CompleteSpace E] in
/-- `(λ - A) (R λ y) = y`. -/
theorem shift_resolventD {lam : ℝ} (hlam : lam ≠ 0) (y : E) :
    lam • (resolventD hA hR lam hlam y : E) - A (resolventD hA hR lam hlam y) = y := by
  rw [← shift_apply]
  exact (LinearEquiv.ofBijective (shift A lam) (shift_bijective hA hR hlam)).apply_symm_apply y

omit [CompleteSpace E] in
/-- `R λ ((λ - A) z) = z` for `z ∈ D`. -/
theorem resolventD_shift {lam : ℝ} (hlam : lam ≠ 0) (z : D) :
    resolventD hA hR lam hlam (lam • (z : E) - A z) = z := by
  rw [← shift_apply]
  exact (LinearEquiv.ofBijective (shift A lam) (shift_bijective hA hR hlam)).symm_apply_apply z

omit [CompleteSpace E] in
/-- The solution of `λ z - A z = y` is the resolvent applied to `y`. -/
theorem resolventD_eq {lam : ℝ} (hlam : lam ≠ 0) {y : E} {z : D} (h : lam • (z : E) - A z = y) :
    resolventD hA hR lam hlam y = z := by
  rw [← h]; exact resolventD_shift hA hR hlam z

omit [CompleteSpace E] in
/-- The resolvent, with values in the domain, is bounded by `1 / |λ|`. -/
theorem norm_resolventD_le {lam : ℝ} (hlam : lam ≠ 0) (y : E) :
    ‖(resolventD hA hR lam hlam y : E)‖ ≤ |lam|⁻¹ * ‖y‖ := by
  have h := norm_shift_apply_ge hA lam (resolventD hA hR lam hlam y)
  rw [shift_apply, shift_resolventD] at h
  have hpos : 0 < |lam| := abs_pos.mpr hlam
  rw [inv_mul_eq_div, le_div_iff₀ hpos, mul_comm]
  exact h

omit [CompleteSpace E] in
/-- The resolvent `R λ = (λ - A)⁻¹` as a bounded operator on `E`. -/
def resolvent (lam : ℝ) (hlam : lam ≠ 0) : E →L[ℝ] E :=
  (D.subtype ∘ₗ resolventD hA hR lam hlam).mkContinuous |lam|⁻¹ fun y ↦
    norm_resolventD_le hA hR hlam y

omit [CompleteSpace E] in
/-- The resolvent as a bounded operator has the values of `resolventD`. -/
theorem resolvent_apply {lam : ℝ} (hlam : lam ≠ 0) (y : E) :
    resolvent hA hR lam hlam y = (resolventD hA hR lam hlam y : E) := rfl

omit [CompleteSpace E] in
/-- The resolvent takes values in the domain. -/
theorem resolvent_apply_mem {lam : ℝ} (hlam : lam ≠ 0) (y : E) :
    resolvent hA hR lam hlam y ∈ D := by
  rw [resolvent_apply]; exact Subtype.mem _

omit [CompleteSpace E] in
/-- `(λ - A) (R λ y) = y`, with the membership proof `resolvent_apply_mem`. -/
theorem shift_resolvent {lam : ℝ} (hlam : lam ≠ 0) (y : E) :
    lam • resolvent hA hR lam hlam y -
    A ⟨resolvent hA hR lam hlam y, resolvent_apply_mem hA hR hlam y⟩ = y :=
  shift_resolventD hA hR hlam y

omit [CompleteSpace E] in
/-- The resolvent is a left inverse of `λ - A`. -/
theorem resolvent_shift {lam : ℝ} (hlam : lam ≠ 0) (z : D) :
    resolvent hA hR lam hlam (lam • (z : E) - A z) = z := by
  rw [resolvent_apply, resolventD_shift]

omit [CompleteSpace E] in
/-- The resolvent is bounded by `1 / |λ|`. -/
theorem norm_resolvent_apply_le {lam : ℝ} (hlam : lam ≠ 0) (y : E) :
    ‖resolvent hA hR lam hlam y‖ ≤ |lam|⁻¹ * ‖y‖ :=
  norm_resolventD_le hA hR hlam y

omit [CompleteSpace E] in
/-- `‖λ R λ‖ ≤ 1`. -/
theorem opNorm_smul_resolvent_le {lam : ℝ} (hlam : lam ≠ 0) :
    ‖lam • resolvent hA hR lam hlam‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y ↦ by
    rw [smul_apply, norm_smul, Real.norm_eq_abs, one_mul]
    have h := norm_resolvent_apply_le hA hR hlam y
    have hpos : 0 < |lam| := abs_pos.mpr hlam
    calc |lam| * ‖resolvent hA hR lam hlam y‖ ≤ |lam| * (|lam|⁻¹ * ‖y‖) := by gcongr
      _ = ‖y‖ := by field_simp

omit [CompleteSpace E] in
/-- `λ R λ z - z = R λ (A z)` for `z ∈ D`. -/
theorem smul_resolvent_sub {lam : ℝ} (hlam : lam ≠ 0) (z : D) :
    lam • resolvent hA hR lam hlam z - z = resolvent hA hR lam hlam (A z) := by
  have h := resolvent_shift hA hR hlam z
  rw [map_sub, map_smul] at h
  calc lam • resolvent hA hR lam hlam z - z
      = lam • resolvent hA hR lam hlam z - (lam • resolvent hA hR lam hlam z
          - resolvent hA hR lam hlam (A z)) := by rw [h]
    _ = resolvent hA hR lam hlam (A z) := by abel

omit [CompleteSpace E] in
/-- Resolvent identity: `(μ - λ) R λ R μ y = R λ y - R μ y`. -/
theorem resolvent_identity {lam mu : ℝ} (hlam : lam ≠ 0) (hmu : mu ≠ 0) (y : E) :
    (mu - lam) • resolvent hA hR lam hlam (resolvent hA hR mu hmu y)
      = resolvent hA hR lam hlam y - resolvent hA hR mu hmu y := by
  set u := resolventD hA hR mu hmu y with hu
  set v := resolventD hA hR lam hlam y with hv
  have hu' : mu • (u : E) - A u = y := shift_resolventD hA hR hmu y
  have hv' : lam • (v : E) - A v = y := shift_resolventD hA hR hlam y
  have key : lam • ((v - u : D) : E) - A (v - u) = (mu - lam) • (u : E) := by
    rw [map_sub, Submodule.coe_sub, smul_sub, sub_smul]
    have : lam • (v : E) - A v = mu • (u : E) - A u := hv'.trans hu'.symm
    rw [sub_eq_iff_eq_add] at this
    rw [this]; abel
  have h2 := resolventD_eq hA hR hlam key
  have h3 : resolvent hA hR lam hlam ((mu - lam) • (u : E)) = (v : E) - (u : E) := by
    rw [resolvent_apply, h2, Submodule.coe_sub]
  calc (mu - lam) • resolvent hA hR lam hlam (resolvent hA hR mu hmu y)
      = resolvent hA hR lam hlam ((mu - lam) • (u : E)) := by rw [← map_smul]; rfl
    _ = (v : E) - (u : E) := h3
    _ = resolvent hA hR lam hlam y - resolvent hA hR mu hmu y := rfl

omit [CompleteSpace E] in
/-- Resolvents commute. -/
theorem commute_resolvent {lam mu : ℝ} (hlam : lam ≠ 0) (hmu : mu ≠ 0) :
    Commute (resolvent hA hR lam hlam) (resolvent hA hR mu hmu) := by
  rcases eq_or_ne lam mu with h | h
  · subst h; exact Commute.refl _
  · ext y
    have hne : mu - lam ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
    have h1 := resolvent_identity hA hR hlam hmu y
    have h2 := resolvent_identity hA hR hmu hlam y
    have h2' : (mu - lam) • resolvent hA hR mu hmu (resolvent hA hR lam hlam y)
        = resolvent hA hR lam hlam y - resolvent hA hR mu hmu y := by
      rw [← neg_sub, neg_smul, h2, neg_sub]
    exact smul_right_injective E hne (h1.trans h2'.symm)

omit [CompleteSpace E] in
/-- `(R λ)* = -R (-λ)`: `⟪R λ y, w⟫ = -⟪y, R μ w⟫` when `μ = -λ`. -/
theorem inner_resolvent {lam mu : ℝ} (hlam : lam ≠ 0) (hmu : mu ≠ 0) (hlm : mu = -lam) (y w : E) :
    ⟪resolvent hA hR lam hlam y, w⟫_ℝ = -⟪y, resolvent hA hR mu hmu w⟫_ℝ := by
  set z := resolventD hA hR lam hlam y with hz
  set z' := resolventD hA hR mu hmu w with hz'
  have hy : lam • (z : E) - A z = y := shift_resolventD hA hR hlam y
  have hw : mu • (z' : E) - A z' = w := shift_resolventD hA hR hmu w
  rw [resolvent_apply, resolvent_apply, ← hz, ← hz']
  conv_lhs => rw [← hw]
  conv_rhs => rw [← hy]
  rw [inner_sub_right, inner_smul_right, inner_sub_left, inner_smul_left, hA z z', hlm]
  simp only [RCLike.conj_to_real]
  ring

/-- `D` is dense in `E`: `D^⊥ = 0` because `y ⊥ D` and `y = (1 - A) z` force `z = 0`. -/
theorem dense_domain : Dense (D : Set E) := by
  rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff,
    Submodule.eq_bot_iff]
  intro y hy
  rw [Submodule.mem_orthogonal] at hy
  set z := resolventD hA hR 1 one_ne_zero y with hz
  have hy' : (1 : ℝ) • (z : E) - A z = y := shift_resolventD hA hR one_ne_zero y
  rw [one_smul] at hy'
  have h0 : ⟪(z : E), y⟫_ℝ = 0 := hy z z.property
  rw [← hy', inner_sub_right, hA.inner_self', sub_zero, real_inner_self_eq_norm_sq] at h0
  have hz0 : (z : E) = 0 := by
    have := pow_eq_zero_iff (n := 2) two_ne_zero |>.mp h0
    exact norm_eq_zero.mp this
  rw [← hy', hz0]
  have : z = 0 := Subtype.ext hz0
  rw [this, map_zero, sub_zero]

end Unbounded

/-! ### The approximating groups `exp (t • B n)` and their strong limit -/

section Construction

variable {D : Submodule ℝ E} {A : D →ₗ[ℝ] E} (hA : IsSkewSymmetric A) (hR : HasResolventRange A)
include hA hR

/-- `μₙ R μₙ y → y` whenever `|μₙ| → ∞`. -/
theorem tendsto_smul_resolvent {mu : ℕ → ℝ} (hmu : ∀ n, mu n ≠ 0)
    (hlim : Tendsto (fun n ↦ |mu n|) atTop atTop) (y : E) :
    Tendsto (fun n ↦ mu n • resolvent hA hR (mu n) (hmu n) y) atTop (𝓝 y) := by
  have hT : ∀ n, ‖mu n • resolvent hA hR (mu n) (hmu n)‖ ≤ 1 := fun n ↦
    opNorm_smul_resolvent_le hA hR (hmu n)
  have h1 : ‖(1 : E →L[ℝ] E)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  have key : ∀ z ∈ (D : Set E), Tendsto (fun n ↦ (mu n • resolvent hA hR (mu n) (hmu n)) z)
      atTop (𝓝 ((1 : E →L[ℝ] E) z)) := by
    intro z hz
    have heq : ∀ n, (mu n • resolvent hA hR (mu n) (hmu n)) z - z
        = resolvent hA hR (mu n) (hmu n) (A ⟨z, hz⟩) := fun n ↦
      smul_resolvent_sub hA hR (hmu n) ⟨z, hz⟩
    have h2 : Tendsto (fun n ↦ resolvent hA hR (mu n) (hmu n) (A ⟨z, hz⟩)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero (fun n ↦ norm_nonneg _)
        (fun n ↦ norm_resolvent_apply_le hA hR (hmu n) _) ?_
      have : Tendsto (fun n ↦ |mu n|⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hlim
      simpa using this.mul_const ‖A ⟨z, hz⟩‖
    rw [one_apply_eq_self, ← tendsto_sub_nhds_zero_iff]
    exact h2.congr fun n ↦ (heq n).symm
  have := tendsto_apply_of_dense hT h1 (dense_domain hA hR) key y
  simpa only [one_apply_eq_self, smul_apply] using this

omit hA hR in
/-- The number `n + 1` is nonzero in `ℝ`. -/
theorem natSucc_ne_zero (n : ℕ) : ((n : ℝ) + 1) ≠ 0 := by positivity

omit hA hR in
/-- The number `-(n + 1)` is nonzero in `ℝ`. -/
theorem neg_natSucc_ne_zero (n : ℕ) : -((n : ℝ) + 1) ≠ 0 := neg_ne_zero.mpr (by positivity)

omit hA hR in
/-- The numbers `|n + 1|` tend to infinity. -/
theorem tendsto_abs_natSucc : Tendsto (fun n : ℕ ↦ |(n : ℝ) + 1|) atTop atTop := by
  have : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  exact this.congr fun n ↦ (abs_of_pos (by positivity)).symm

omit hA hR in
/-- The numbers `|-(n + 1)|` tend to infinity. -/
theorem tendsto_abs_neg_natSucc : Tendsto (fun n : ℕ ↦ |-((n : ℝ) + 1)|) atTop atTop := by
  simpa only [abs_neg] using tendsto_abs_natSucc

/-- The bounded skew-adjoint approximants `B n = ((n+1)²/2) (R (n+1) + R (-(n+1)))`. -/
def yosida (n : ℕ) : E →L[ℝ] E :=
  (((n : ℝ) + 1) ^ 2 / 2) • (resolvent hA hR ((n : ℝ) + 1) (natSucc_ne_zero n)
    + resolvent hA hR (-((n : ℝ) + 1)) (neg_natSucc_ne_zero n))

omit [CompleteSpace E] in
/-- `yosida hA hR n` is skew-adjoint. -/
theorem yosida_skewAdjoint (n : ℕ) : IsSkewAdjointCLM (yosida hA hR n) := by
  intro x y
  simp only [yosida, smul_apply, add_apply, inner_smul_left, inner_smul_right, inner_add_left,
    inner_add_right, RCLike.conj_to_real]
  rw [inner_resolvent hA hR (natSucc_ne_zero n) (neg_natSucc_ne_zero n) rfl x y,
    inner_resolvent hA hR (neg_natSucc_ne_zero n) (natSucc_ne_zero n) (neg_neg _).symm x y]
  ring

omit [CompleteSpace E] in
/-- The Yosida approximations commute with the resolvents. -/
theorem commute_yosida_resolvent (n : ℕ) {lam : ℝ} (hlam : lam ≠ 0) :
    Commute (yosida hA hR n) (resolvent hA hR lam hlam) :=
  ((commute_resolvent hA hR _ hlam).add_left (commute_resolvent hA hR _ hlam)).smul_left _

omit [CompleteSpace E] in
/-- The Yosida approximations commute with each other. -/
theorem commute_yosida (n m : ℕ) : Commute (yosida hA hR n) (yosida hA hR m) :=
  ((commute_yosida_resolvent hA hR n _).add_right (commute_yosida_resolvent hA hR n _)).smul_right _

omit [CompleteSpace E] in
/-- `B n z = ½ ((n+1) R (n+1) (A z) + (-(n+1)) R (-(n+1)) (A z))` for `z ∈ D`. -/
theorem yosida_apply_eq (n : ℕ) (z : D) :
    yosida hA hR n z = (1 / 2 : ℝ) • (((n : ℝ) + 1) • resolvent hA hR ((n : ℝ) + 1)
      (natSucc_ne_zero n) (A z) + (-((n : ℝ) + 1)) • resolvent hA hR (-((n : ℝ) + 1))
      (neg_natSucc_ne_zero n) (A z)) := by
  have h1 := smul_resolvent_sub hA hR (natSucc_ne_zero n) z
  have h2 := smul_resolvent_sub hA hR (neg_natSucc_ne_zero n) z
  simp only [yosida, smul_apply, add_apply]
  rw [← h1, ← h2]
  module

/-- `B n z → A z` for `z ∈ D`. -/
theorem tendsto_yosida (z : D) : Tendsto (fun n ↦ yosida hA hR n z) atTop (𝓝 (A z)) := by
  have h1 := tendsto_smul_resolvent hA hR natSucc_ne_zero tendsto_abs_natSucc (A z)
  have h2 := tendsto_smul_resolvent hA hR neg_natSucc_ne_zero tendsto_abs_neg_natSucc (A z)
  have h := (h1.add h2).const_smul (1 / 2 : ℝ)
  have e : (1 / 2 : ℝ) • (A z + A z) = A z := by
    rw [smul_add, ← add_smul]; norm_num
  rw [e] at h
  exact h.congr fun n ↦ (yosida_apply_eq hA hR n z).symm

/-- The approximating orbits are Cauchy on `D`. -/
theorem cauchySeq_exp_yosida (t : ℝ) (z : D) :
    CauchySeq fun n ↦ exp (t • yosida hA hR n) (z : E) := by
  rw [Metric.cauchySeq_iff]
  intro ε hε
  have hc := (tendsto_yosida hA hR z).cauchySeq
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hc (ε / (|t| + 1)) (by positivity)
  refine ⟨N, fun m hm n hn ↦ ?_⟩
  rw [dist_eq_norm]
  have hmn := hN m hm n hn
  rw [dist_eq_norm] at hmn
  calc ‖exp (t • yosida hA hR m) (z : E) - exp (t • yosida hA hR n) (z : E)‖
      ≤ |t| * ‖yosida hA hR m z - yosida hA hR n z‖ :=
        IsSkewAdjointCLM.norm_exp_smul_sub_exp_smul_le (yosida_skewAdjoint hA hR m)
          (yosida_skewAdjoint hA hR n) (commute_yosida hA hR m n) t z
    _ ≤ (|t| + 1) * ‖yosida hA hR m z - yosida hA hR n z‖ :=
        mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    _ < (|t| + 1) * (ε / (|t| + 1)) := mul_lt_mul_of_pos_left hmn (by positivity)
    _ = ε := by field_simp

/-! #### Properties of a strong limit `S` of `exp (t • B n)` -/

variable {S : ℝ → E →L[ℝ] E}
  (hS : ∀ t y, Tendsto (fun n ↦ exp (t • yosida hA hR n) y) atTop (𝓝 (S t y)))
include hS

omit [CompleteSpace E] in
/-- `S 0` equals one. -/
theorem limit_zero : S 0 = 1 := by
  ext y
  refine tendsto_nhds_unique (hS 0 y) ?_
  simp only [exp_zero_smul, one_apply_eq_self]
  exact tendsto_const_nhds

/-- The norm of `S t y` equals the norm of `y`. -/
theorem limit_norm (t : ℝ) (y : E) : ‖S t y‖ = ‖y‖ := by
  refine tendsto_nhds_unique (hS t y).norm ?_
  exact tendsto_const_nhds.congr fun n ↦
    ((yosida_skewAdjoint hA hR n).norm_exp_smul_apply t y).symm

/-- `S (s + t)` equals `S s * S t`. -/
theorem limit_add (s t : ℝ) : S (s + t) = S s * S t := by
  ext y
  refine tendsto_nhds_unique (hS (s + t) y) ?_
  have h1 : ∀ n, exp ((s + t) • yosida hA hR n) y
      = exp (s • yosida hA hR n) (exp (t • yosida hA hR n) y - S t y)
        + exp (s • yosida hA hR n) (S t y) := by
    intro n
    rw [exp_smul_add, map_sub, sub_add_cancel]; rfl
  have h2 : Tendsto (fun n ↦ exp (s • yosida hA hR n) (exp (t • yosida hA hR n) y - S t y))
      atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h3 := tendsto_zero_iff_norm_tendsto_zero.1 (tendsto_sub_nhds_zero_iff.2 (hS t y))
    exact h3.congr fun n ↦ ((yosida_skewAdjoint hA hR n).norm_exp_smul_apply s _).symm
  have h4 := h2.add (hS s (S t y))
  rw [zero_add] at h4
  exact h4.congr fun n ↦ (h1 n).symm

/-- Uniform-in-`t` estimate: `‖exp (t • B n) y - S t y‖ ≤ 2 ‖y - w‖ + |t| ‖B n w - A w‖`
for every `w ∈ D`. -/
theorem norm_exp_yosida_sub_limit_le (n : ℕ) (t : ℝ) (y : E) {w : E} (hw : w ∈ D) :
    ‖exp (t • yosida hA hR n) y - S t y‖
      ≤ 2 * ‖y - w‖ + |t| * ‖yosida hA hR n w - A ⟨w, hw⟩‖ := by
  have hw1 : ‖exp (t • yosida hA hR n) w - S t w‖ ≤ |t| * ‖yosida hA hR n w - A ⟨w, hw⟩‖ := by
    refine le_of_tendsto_of_tendsto (b := atTop)
      (f := fun m ↦ ‖exp (t • yosida hA hR n) w - exp (t • yosida hA hR m) w‖)
      (g := fun m ↦ |t| * ‖yosida hA hR n w - yosida hA hR m w‖) ?_ ?_
      (Eventually.of_forall fun m ↦ ?_)
    · exact (tendsto_const_nhds.sub (hS t w)).norm
    · exact ((tendsto_const_nhds.sub (tendsto_yosida hA hR ⟨w, hw⟩)).norm).const_mul _
    · exact IsSkewAdjointCLM.norm_exp_smul_sub_exp_smul_le (yosida_skewAdjoint hA hR n)
        (yosida_skewAdjoint hA hR m) (commute_yosida hA hR n m) t w
  have e1 : ‖exp (t • yosida hA hR n) (y - w)‖ = ‖y - w‖ :=
    (yosida_skewAdjoint hA hR n).norm_exp_smul_apply _ _
  have e2 : ‖S t (w - y)‖ = ‖y - w‖ := by rw [limit_norm hA hR hS, norm_sub_rev]
  calc ‖exp (t • yosida hA hR n) y - S t y‖
      = ‖exp (t • yosida hA hR n) (y - w) + (exp (t • yosida hA hR n) w - S t w)
          + S t (w - y)‖ := by
        congr 1; simp only [map_sub]; abel
    _ ≤ ‖exp (t • yosida hA hR n) (y - w)‖ + ‖exp (t • yosida hA hR n) w - S t w‖
          + ‖S t (w - y)‖ := norm_add₃_le
    _ ≤ ‖y - w‖ + |t| * ‖yosida hA hR n w - A ⟨w, hw⟩‖ + ‖y - w‖ := by
        rw [e1, e2]; gcongr
    _ = 2 * ‖y - w‖ + |t| * ‖yosida hA hR n w - A ⟨w, hw⟩‖ := by ring

/-- Locally uniform convergence in `t` of `exp (t • B n) (y n)` to `S t y₀` when `y n → y₀`. -/
theorem tendstoLocallyUniformly_exp_yosida {y : ℕ → E} {y₀ : E} (hy : Tendsto y atTop (𝓝 y₀)) :
    TendstoLocallyUniformly (fun n t ↦ exp (t • yosida hA hR n) (y n)) (fun t ↦ S t y₀)
      atTop := by
  rw [tendstoLocallyUniformly_iff_forall_isCompact]
  intro K hK
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨T, hT⟩ := hK.isBounded.subset_closedBall 0
  obtain ⟨w, hw, hyw⟩ := (dense_domain hA hR).exists_dist_lt y₀ (by positivity : (0:ℝ) < ε / 8)
  rw [dist_eq_norm] at hyw
  have h1 : Tendsto (fun n ↦ T * ‖yosida hA hR n w - A ⟨w, hw⟩‖) atTop (𝓝 0) := by
    have := ((tendsto_sub_nhds_zero_iff.2 (tendsto_yosida hA hR ⟨w, hw⟩)).norm).const_mul T
    simpa using this
  have h2 : Tendsto (fun n ↦ ‖y n - y₀‖) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.1 (tendsto_sub_nhds_zero_iff.2 hy)
  have ev1 : ∀ᶠ n in atTop, T * ‖yosida hA hR n w - A ⟨w, hw⟩‖ < ε / 4 :=
    h1.eventually (gt_mem_nhds (by positivity))
  have ev2 : ∀ᶠ n in atTop, ‖y n - y₀‖ < ε / 4 := h2.eventually (gt_mem_nhds (by positivity))
  filter_upwards [ev1, ev2] with n hn1 hn2 t ht
  rw [dist_eq_norm]
  have htT : |t| ≤ T := by
    have := hT ht
    rwa [mem_closedBall_zero_iff, Real.norm_eq_abs] at this
  have e1 : ‖S t y₀ - exp (t • yosida hA hR n) (y n)‖
      ≤ ‖y n - y₀‖ + ‖exp (t • yosida hA hR n) y₀ - S t y₀‖ := by
    calc ‖S t y₀ - exp (t • yosida hA hR n) (y n)‖
        = ‖(exp (t • yosida hA hR n) (y n) - exp (t • yosida hA hR n) y₀)
            + (exp (t • yosida hA hR n) y₀ - S t y₀)‖ := by
          rw [norm_sub_rev]; congr 1; abel
      _ ≤ ‖exp (t • yosida hA hR n) (y n) - exp (t • yosida hA hR n) y₀‖
            + ‖exp (t • yosida hA hR n) y₀ - S t y₀‖ := norm_add_le _ _
      _ = ‖y n - y₀‖ + ‖exp (t • yosida hA hR n) y₀ - S t y₀‖ := by
          rw [← map_sub, (yosida_skewAdjoint hA hR n).norm_exp_smul_apply]
  have e2 := norm_exp_yosida_sub_limit_le hA hR hS n t y₀ hw
  have e3 : |t| * ‖yosida hA hR n w - A ⟨w, hw⟩‖ ≤ T * ‖yosida hA hR n w - A ⟨w, hw⟩‖ :=
    mul_le_mul_of_nonneg_right htT (norm_nonneg _)
  linarith

/-- The map `fun t ↦ S t y` is continuous. -/
theorem continuous_limit (y : E) : Continuous fun t ↦ S t y :=
  (tendstoLocallyUniformly_exp_yosida hA hR hS (tendsto_const_nhds (x := y))).continuous
    (Eventually.of_forall fun n ↦ continuous_exp_smul_apply (yosida hA hR n) y).frequently

/-- The derivative identity `d/dt S t z = S t (A z)` for `z ∈ D`. -/
theorem hasDerivAt_limit (t : ℝ) (z : D) :
    HasDerivAt (fun t ↦ S t (z : E)) (S t (A z)) t := by
  have hf' := tendstoLocallyUniformly_exp_yosida hA hR hS (tendsto_yosida hA hR z)
  exact hasDerivAt_of_tendstoLocallyUniformlyOn isOpen_univ hf'.tendstoLocallyUniformlyOn
    (Eventually.of_forall fun n t _ ↦ hasDerivAt_exp_smul_apply (yosida hA hR n) (z : E) t)
    (fun t _ ↦ hS t z) (Set.mem_univ t)

omit [CompleteSpace E] in
/-- `S t` commutes with the resolvents. -/
theorem resolvent_limit {lam : ℝ} (hlam : lam ≠ 0) (t : ℝ) (y : E) :
    resolvent hA hR lam hlam (S t y) = S t (resolvent hA hR lam hlam y) := by
  refine tendsto_nhds_unique ?_ (hS t (resolvent hA hR lam hlam y))
  have h1 : Tendsto (fun n ↦ resolvent hA hR lam hlam (exp (t • yosida hA hR n) y)) atTop
      (𝓝 (resolvent hA hR lam hlam (S t y))) :=
    ((resolvent hA hR lam hlam).continuous.tendsto _).comp (hS t y)
  refine h1.congr fun n ↦ ?_
  have hc : Commute (exp (t • yosida hA hR n)) (resolvent hA hR lam hlam) :=
    ((commute_yosida_resolvent hA hR n hlam).smul_left t).exp_left
  exact congrArg (fun T : E →L[ℝ] E ↦ T y) hc.eq.symm

omit [CompleteSpace E] in
/-- Invariance of `D` and commutation with `A`: `S t z ∈ D`, `A (S t z) = S t (A z)`. -/
theorem limit_mem (t : ℝ) (z : D) : ∃ hz : S t z ∈ D, A ⟨S t z, hz⟩ = S t (A z) := by
  set u : D := resolventD hA hR 1 one_ne_zero (S t ((1 : ℝ) • (z : E) - A z)) with hu
  have hu1 : (u : E) = S t z := by
    rw [hu, ← resolvent_apply, resolvent_limit hA hR hS one_ne_zero, resolvent_shift]
  have hu2 : (1 : ℝ) • (u : E) - A u = S t ((1 : ℝ) • (z : E) - A z) :=
    shift_resolventD hA hR one_ne_zero _
  have hmem : S t z ∈ D := by rw [← hu1]; exact u.property
  refine ⟨hmem, ?_⟩
  have heq : (⟨S t z, hmem⟩ : D) = u := Subtype.ext hu1.symm
  rw [heq]
  rw [one_smul, hu1, map_sub, map_smul, one_smul] at hu2
  exact sub_right_inj.mp hu2

end Construction

/-! ### Stone's theorem -/

/-- A strongly continuous one-parameter group of isometries. -/
structure IsIsometryGroup (S : ℝ → E →L[ℝ] E) : Prop where
  /-- `S 0` is the identity. -/
  map_zero : S 0 = 1
  /-- `S (s + t) = S s S t` for all `s, t`. -/
  map_add : ∀ s t, S (s + t) = S s * S t
  /-- Every `S t` preserves the norm. -/
  norm_apply : ∀ t z, ‖S t z‖ = ‖z‖
  /-- The orbits are continuous. -/
  continuous_apply : ∀ z, Continuous fun t ↦ S t z

/-- `S` is generated by `A` on `D`: `D` is invariant, `A (S t z) = S t (A z)` and
`d/dt S t z = S t (A z)` for `z ∈ D`. -/
structure IsGeneratedBy {D : Submodule ℝ E} (S : ℝ → E →L[ℝ] E) (A : D →ₗ[ℝ] E) : Prop where
  /-- The domain `D` is invariant under the group. -/
  mem : ∀ (t : ℝ) (z : D), S t z ∈ D
  /-- `A` commutes with the group on `D`. -/
  map_apply : ∀ (t : ℝ) (z : D), A ⟨S t z, mem t z⟩ = S t (A z)
  /-- The orbit of `z ∈ D` has the derivative `S t (A z)`. -/
  hasDerivAt : ∀ (t : ℝ) (z : D), HasDerivAt (fun s ↦ S s (z : E)) (S t (A z)) t

/-- **Stone's theorem** (skew-symmetric form / Lumer–Phillips for isometry groups): a
skew-symmetric operator `A : D →ₗ[ℝ] E` on a real Hilbert space with `Ran (λ - A) = E` for all
`λ ≠ 0` generates a strongly continuous group of isometries `S` with `S t z ∈ D`,
`A (S t z) = S t (A z)` and `d/dt S t z = S t (A z)` for `z ∈ D`. -/
theorem IsSkewSymmetric.exists_isIsometryGroup_isGeneratedBy {D : Submodule ℝ E}
    {A : D →ₗ[ℝ] E} (hA : IsSkewSymmetric A) (hR : HasResolventRange A) :
    ∃ S : ℝ → E →L[ℝ] E, IsIsometryGroup S ∧ IsGeneratedBy S A := by
  have hcs : ∀ t y, CauchySeq fun n ↦ exp (t • yosida hA hR n) y := fun t y ↦
    cauchySeq_apply_of_dense (T := fun n ↦ exp (t • yosida hA hR n)) (C := 1)
      (fun n ↦ (yosida_skewAdjoint hA hR n).opNorm_exp_smul_le t) (dense_domain hA hR)
      (fun z hz ↦ cauchySeq_exp_yosida hA hR t ⟨z, hz⟩) y
  have hex : ∀ t, ∃ T' : E →L[ℝ] E,
      ∀ y, Tendsto (fun n ↦ exp (t • yosida hA hR n) y) atTop (𝓝 (T' y)) := fun t ↦
    exists_strongLimit (fun n ↦ (yosida_skewAdjoint hA hR n).opNorm_exp_smul_le t) (hcs t)
  choose S hS using hex
  exact ⟨S, ⟨limit_zero hA hR hS, limit_add hA hR hS, limit_norm hA hR hS,
    continuous_limit hA hR hS⟩,
    ⟨fun t z ↦ (limit_mem hA hR hS t z).1, fun t z ↦ (limit_mem hA hR hS t z).2,
      hasDerivAt_limit hA hR hS⟩⟩

end

end StoneTheorem
