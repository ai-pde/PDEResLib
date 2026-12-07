import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Module
import Mathlib.Analysis.InnerProductSpace.Dual
import PDEResearchLib.Toolkit.FunctionalAnalysis.Library.HilbertSpaces

/-!
# Stone's theorem and the semigroup method for abstract wave equations

Adapted, with proofs, from the reference PDE snapshot:
`PDE/Background/FunctionalAnalysis/StoneTheorem.lean` (Stone's theorem for skew-symmetric
operators with the resolvent range condition, `ref:b0e74ea10001f93c30bffd26`),
`PDE/Methods/Semigroup/WaveGeneratorEnergySpace.lean` (the operator of a form,
`ref:6adc60f75456c242c35b551c`) and `PDE/Methods/Semigroup/WaveEnergySpaceStone.lean` (energy space,
wave operator, skew-symmetry, range condition and the energy solution
`ref:9ce0cd474ff6ad69ecb2bb9b`, `ref:a019229c378dbfa24c8cccf4`, `ref:a23f07f40faa9a2720e467e6`,
`ref:87ab91f1c6bb0f818f303d84`, `ref:d025b133d9b5395b2a1bb115`).

Encoding decisions (frozen): an abstract wave problem is a real Hilbert space `V` with a bounded
symmetric coercive form (`CoerciveSymmForm V`), a Hilbert space `H` and an injective bounded
`ι : V →L[ℝ] H` with dense range; the energy space `EnergySpace 𝔅 H` is a type synonym of
`V × H` with inner product `B(u,φ) + (v,ψ)_H`.
-/

namespace Library

/-! ## L12: Stone’s theorem and the semigroup method for abstract wave equations -/

section
-- Adapted from reference `PDE/Background/FunctionalAnalysis/StoneTheorem.lean`
/-!
# Stone's theorem for skew-symmetric operators on a real Hilbert space

Let `E` be a real Hilbert space, `D ⊆ E` a submodule and `A : D →ₗ[ℝ] E` a linear operator which
is **skew-symmetric** (`⟪A z, w⟫ = -⟪z, A w⟫` for `z, w ∈ D`) and satisfies the **range
condition** `Ran (λ - A) = E` for every `λ ≠ 0` (this is `Ran (λ ∓ A) = E` for all `λ > 0`; it is
what the Lax–Milgram step of the semigroup method for the wave equation provides, see
`WaveSemigroup.exists_wave_resolvent`). Then `A` generates a strongly continuous one-parameter
group of isometries `S : ℝ → E →L[ℝ] E` (`stone`):

* `S 0 = 1`, `S (s + t) = S s * S t`, `‖S t z‖ = ‖z‖`, `t ↦ S t z` continuous (`IsIsometryGroup`);
* for `z ∈ D`: `S t z ∈ D`, `A (S t z) = S t (A z)` and `HasDerivAt (fun t => S t z) (S t (A z)) t`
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

/-- If `K` is skew-adjoint, then `⟪K x, x⟫_ℝ` vanishes. -/
theorem inner_self (hK : IsSkewAdjointCLM K) (x : E) : ⟪K x, x⟫_ℝ = 0 := by
  have h1 := hK x x
  have h2 : ⟪x, K x⟫_ℝ = ⟪K x, x⟫_ℝ := real_inner_comm _ _
  linarith

/-- If `K` is skew-adjoint and `L` is skew-adjoint, then `K + L` is skew-adjoint. -/
theorem add (hK : IsSkewAdjointCLM K) (hL : IsSkewAdjointCLM L) : IsSkewAdjointCLM (K + L) := by
  intro x y
  simp only [add_apply, inner_add_left, inner_add_right, hK x y, hL x y]
  ring

/-- If `K` is skew-adjoint, then `-K` is skew-adjoint. -/
theorem neg (hK : IsSkewAdjointCLM K) : IsSkewAdjointCLM (-K) := by
  intro x y
  simp only [neg_apply, inner_neg_left, inner_neg_right, hK x y]

/-- If `K` is skew-adjoint and `L` is skew-adjoint, then `K - L` is skew-adjoint. -/
theorem sub (hK : IsSkewAdjointCLM K) (hL : IsSkewAdjointCLM L) : IsSkewAdjointCLM (K - L) := by
  rw [sub_eq_add_neg]; exact hK.add hL.neg

end IsSkewAdjointCLM

/-- `exp ((0 : ℝ) • K)` equals one. -/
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
    HasDerivAt (fun s : ℝ => exp (s • K) z) (exp (t • K) (K z)) t := by
  have h := (hasDerivAt_exp_smul_const K t).clm_apply (hasDerivAt_const t z)
  simpa using h

/-- `fun s : ℝ => exp (s • K) z` is continuous. -/
theorem continuous_exp_smul_apply (K : E →L[ℝ] E) (z : E) :
    Continuous fun s : ℝ => exp (s • K) z :=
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
  have hf : ∀ s : ℝ, HasDerivAt (fun s : ℝ => ⟪exp (s • K) z, exp (s • K) z⟫_ℝ) 0 s := by
    intro s
    have h := (hasDerivAt_exp_smul_apply K z s).inner ℝ (hasDerivAt_exp_smul_apply K z s)
    refine h.congr_deriv ?_
    rw [exp_smul_apply_apply, hK.inner_self, real_inner_comm, hK.inner_self, add_zero]
  have hconst := is_const_of_deriv_eq_zero (fun s => (hf s).differentiableAt)
    (fun s => (hf s).deriv) t 0
  simp only [exp_zero_smul, one_apply_eq_self, real_inner_self_eq_norm_sq] at hconst
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 hconst

/-- If `K` is skew-adjoint, then the norm of `exp (t • K)` is bounded above by `1`. -/
theorem opNorm_exp_smul_le (hK : IsSkewAdjointCLM K) (t : ℝ) : ‖exp (t • K)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => by
    rw [hK.norm_exp_smul_apply, one_mul]

/-- Lipschitz bound `‖exp (t • K) z - z‖ ≤ |t| ‖K z‖`. -/
theorem norm_exp_smul_sub_le (hK : IsSkewAdjointCLM K) (t : ℝ) (z : E) :
    ‖exp (t • K) z - z‖ ≤ |t| * ‖K z‖ := by
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun s : ℝ => exp (s • K) z)
    (f' := fun s : ℝ => exp (s • K) (K z)) (s := Set.univ) (C := ‖K z‖) (x := 0) (y := t)
    (fun s _ => (hasDerivAt_exp_smul_apply K z s).hasDerivWithinAt)
    (fun s _ => (hK.norm_exp_smul_apply s (K z)).le) convex_univ (Set.mem_univ _) (Set.mem_univ _)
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
    (h : ∀ z ∈ s, Tendsto (fun i => T i z) l (𝓝 (T' z))) (y : E) :
    Tendsto (fun i => T i y) l (𝓝 (T' y)) := by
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
    (hs : Dense s) (h : ∀ z ∈ s, CauchySeq fun n => T n z) (y : E) :
    CauchySeq fun n => T n y := by
  rw [Metric.cauchySeq_iff]
  intro ε hε
  have hC : 0 ≤ C := (norm_nonneg _).trans (hT 0)
  have hδ : 0 < ε / (4 * (C + 1)) := by positivity
  obtain ⟨w, hw, hyw⟩ := hs.exists_dist_lt y hδ
  rw [dist_eq_norm] at hyw
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 (h w hw) (ε / 2) (by positivity)
  refine ⟨N, fun m hm n hn => ?_⟩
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
    (h : ∀ y, CauchySeq fun n => T n y) :
    ∃ T' : E →L[ℝ] E, ∀ y, Tendsto (fun n => T n y) atTop (𝓝 (T' y)) := by
  have hL : ∀ y, Tendsto (fun n => T n y) atTop (𝓝 (limUnder atTop fun n => T n y)) :=
    fun y => (h y).tendsto_limUnder
  let L : E →ₗ[ℝ] E :=
    { toFun := fun y => limUnder atTop fun n => T n y
      map_add' := fun y y' => by
        refine tendsto_nhds_unique (hL (y + y')) ?_
        simpa only [map_add] using (hL y).add (hL y')
      map_smul' := fun c y => by
        refine tendsto_nhds_unique (hL (c • y)) ?_
        simpa only [map_smul, RingHom.id_apply] using (hL y).const_smul c }
  have hC : 0 ≤ C := (norm_nonneg _).trans (hT 0)
  refine ⟨L.mkContinuous C fun y => ?_, fun y => hL y⟩
  exact le_of_tendsto (hL y).norm
    (Eventually.of_forall fun n => (T n).le_of_opNorm_le (hT n) y)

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
/-- If `IsSkewSymmetric A`, then `⟪A z, (z : E)⟫_ℝ` vanishes. -/
theorem IsSkewSymmetric.inner_self (hA : IsSkewSymmetric A) (z : D) : ⟪A z, (z : E)⟫_ℝ = 0 := by
  have h1 := hA z z
  have h2 : ⟪(z : E), A z⟫_ℝ = ⟪A z, (z : E)⟫_ℝ := real_inner_comm _ _
  linarith

omit [CompleteSpace E] in
/-- If `IsSkewSymmetric A`, then `⟪(z : E), A z⟫_ℝ` vanishes. -/
theorem IsSkewSymmetric.inner_self' (hA : IsSkewSymmetric A) (z : D) : ⟪(z : E), A z⟫_ℝ = 0 := by
  rw [real_inner_comm]; exact hA.inner_self z

omit [CompleteSpace E] in
/-- The operator `λ - A : D →ₗ[ℝ] E`. -/
def shift (A : D →ₗ[ℝ] E) (lam : ℝ) : D →ₗ[ℝ] E := lam • D.subtype - A

omit [CompleteSpace E] in
/-- `shift A lam z` equals `lam • (z : E) - A z`. -/
theorem shift_apply (lam : ℝ) (z : D) : shift A lam z = lam • (z : E) - A z := by
  simp [shift]

omit [CompleteSpace E] in
/-- `|λ| ‖z‖ ≤ ‖(λ - A) z‖` for skew-symmetric `A`. -/
theorem norm_shift_apply_ge (hA : IsSkewSymmetric A) (lam : ℝ) (z : D) :
    |lam| * ‖(z : E)‖ ≤ ‖shift A lam z‖ := by
  have h1 : ⟪shift A lam z, (z : E)⟫_ℝ = lam * (‖(z : E)‖ * ‖(z : E)‖) := by
    rw [shift_apply, inner_sub_left, inner_smul_left, hA.inner_self, real_inner_self_eq_norm_mul_norm]
    simp
  have h2 : |⟪shift A lam z, (z : E)⟫_ℝ| ≤ ‖shift A lam z‖ * ‖(z : E)‖ := abs_real_inner_le_norm _ _
  have hnn : 0 ≤ ‖(z : E)‖ * ‖(z : E)‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  rw [h1, abs_mul, abs_of_nonneg hnn, ← mul_assoc] at h2
  rcases (norm_nonneg (z : E)).eq_or_lt with h0 | h0
  · rw [← h0, mul_zero]; exact norm_nonneg _
  · exact le_of_mul_le_mul_right h2 h0

omit [CompleteSpace E] in
/-- If `IsSkewSymmetric A` and `lam ≠ 0`, then `shift A lam` is injective. -/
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
/-- Assume `IsSkewSymmetric A`, `HasResolventRange A`, and `lam ≠ 0`. Then `shift A lam` is
bijective. -/
theorem shift_bijective (hA : IsSkewSymmetric A) (hR : HasResolventRange A) {lam : ℝ}
    (hlam : lam ≠ 0) : Function.Bijective (shift A lam) :=
  ⟨shift_injective hA hlam, fun y => by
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
/-- If `lam ≠ 0` and `lam • (z : E) - A z = y`, then `resolventD hA hR lam hlam y` equals `z`. -/
theorem resolventD_eq {lam : ℝ} (hlam : lam ≠ 0) {y : E} {z : D} (h : lam • (z : E) - A z = y) :
    resolventD hA hR lam hlam y = z := by
  rw [← h]; exact resolventD_shift hA hR hlam z

omit [CompleteSpace E] in
/-- If `lam ≠ 0`, then the norm of `(resolventD hA hR lam hlam y : E)` is bounded above by
`|lam|⁻¹ * ‖y‖`. -/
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
  (D.subtype ∘ₗ resolventD hA hR lam hlam).mkContinuous |lam|⁻¹ fun y =>
    norm_resolventD_le hA hR hlam y

omit [CompleteSpace E] in
/-- If `lam ≠ 0`, then `resolvent hA hR lam hlam y` equals `(resolventD hA hR lam hlam y : E)`. -/
theorem resolvent_apply {lam : ℝ} (hlam : lam ≠ 0) (y : E) :
    resolvent hA hR lam hlam y = (resolventD hA hR lam hlam y : E) := rfl

omit [CompleteSpace E] in
/-- If `lam ≠ 0`, then `resolvent hA hR lam hlam (lam • (z : E) - A z)` equals `z`. -/
theorem resolvent_shift {lam : ℝ} (hlam : lam ≠ 0) (z : D) :
    resolvent hA hR lam hlam (lam • (z : E) - A z) = z := by
  rw [resolvent_apply, resolventD_shift]

omit [CompleteSpace E] in
/-- If `lam ≠ 0`, then the norm of `resolvent hA hR lam hlam y` is bounded above by `|lam|⁻¹ *
‖y‖`. -/
theorem norm_resolvent_apply_le {lam : ℝ} (hlam : lam ≠ 0) (y : E) :
    ‖resolvent hA hR lam hlam y‖ ≤ |lam|⁻¹ * ‖y‖ :=
  norm_resolventD_le hA hR hlam y

omit [CompleteSpace E] in
/-- `‖λ R λ‖ ≤ 1`. -/
theorem opNorm_smul_resolvent_le {lam : ℝ} (hlam : lam ≠ 0) :
    ‖lam • resolvent hA hR lam hlam‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y => by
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
  have h0 : ⟪(z : E), y⟫_ℝ = 0 := hy z z.2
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
    (hlim : Tendsto (fun n => |mu n|) atTop atTop) (y : E) :
    Tendsto (fun n => mu n • resolvent hA hR (mu n) (hmu n) y) atTop (𝓝 y) := by
  have hT : ∀ n, ‖mu n • resolvent hA hR (mu n) (hmu n)‖ ≤ 1 := fun n =>
    opNorm_smul_resolvent_le hA hR (hmu n)
  have h1 : ‖(1 : E →L[ℝ] E)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  have key : ∀ z ∈ (D : Set E), Tendsto (fun n => (mu n • resolvent hA hR (mu n) (hmu n)) z)
      atTop (𝓝 ((1 : E →L[ℝ] E) z)) := by
    intro z hz
    have heq : ∀ n, (mu n • resolvent hA hR (mu n) (hmu n)) z - z
        = resolvent hA hR (mu n) (hmu n) (A ⟨z, hz⟩) := fun n =>
      smul_resolvent_sub hA hR (hmu n) ⟨z, hz⟩
    have h2 : Tendsto (fun n => resolvent hA hR (mu n) (hmu n) (A ⟨z, hz⟩)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero (fun n => norm_nonneg _)
        (fun n => norm_resolvent_apply_le hA hR (hmu n) _) ?_
      have : Tendsto (fun n => |mu n|⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hlim
      simpa using this.mul_const ‖A ⟨z, hz⟩‖
    rw [one_apply_eq_self, ← tendsto_sub_nhds_zero_iff]
    exact h2.congr fun n => (heq n).symm
  have := tendsto_apply_of_dense hT h1 (dense_domain hA hR) key y
  simpa only [one_apply_eq_self, smul_apply] using this

omit hA hR in
/-- `(n : ℝ) + 1` is nonzero. -/
theorem natSucc_ne_zero (n : ℕ) : ((n : ℝ) + 1) ≠ 0 := by positivity

omit hA hR in
/-- `-((n : ℝ) + 1)` is nonzero. -/
theorem neg_natSucc_ne_zero (n : ℕ) : -((n : ℝ) + 1) ≠ 0 := neg_ne_zero.mpr (by positivity)

omit hA hR in
/-- `(fun n : ℕ => |(n : ℝ) + 1|)` tends to `atTop` at infinity. -/
theorem tendsto_abs_natSucc : Tendsto (fun n : ℕ => |(n : ℝ) + 1|) atTop atTop := by
  have : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  exact this.congr fun n => (abs_of_pos (by positivity)).symm

omit hA hR in
/-- `(fun n : ℕ => |-((n : ℝ) + 1)|)` tends to `atTop` at infinity. -/
theorem tendsto_abs_neg_natSucc : Tendsto (fun n : ℕ => |-((n : ℝ) + 1)|) atTop atTop := by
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
/-- If `lam ≠ 0`, then `yosida hA hR n` commutes with `resolvent hA hR lam hlam`. -/
theorem commute_yosida_resolvent (n : ℕ) {lam : ℝ} (hlam : lam ≠ 0) :
    Commute (yosida hA hR n) (resolvent hA hR lam hlam) :=
  ((commute_resolvent hA hR _ hlam).add_left (commute_resolvent hA hR _ hlam)).smul_left _

omit [CompleteSpace E] in
/-- `yosida hA hR n` commutes with `yosida hA hR m`. -/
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
theorem tendsto_yosida (z : D) : Tendsto (fun n => yosida hA hR n z) atTop (𝓝 (A z)) := by
  have h1 := tendsto_smul_resolvent hA hR natSucc_ne_zero tendsto_abs_natSucc (A z)
  have h2 := tendsto_smul_resolvent hA hR neg_natSucc_ne_zero tendsto_abs_neg_natSucc (A z)
  have h := (h1.add h2).const_smul (1 / 2 : ℝ)
  have e : (1 / 2 : ℝ) • (A z + A z) = A z := by
    rw [smul_add, ← add_smul]; norm_num
  rw [e] at h
  exact h.congr fun n => (yosida_apply_eq hA hR n z).symm

/-- The approximating orbits are Cauchy on `D`. -/
theorem cauchySeq_exp_yosida (t : ℝ) (z : D) :
    CauchySeq fun n => exp (t • yosida hA hR n) (z : E) := by
  rw [Metric.cauchySeq_iff]
  intro ε hε
  have hc := (tendsto_yosida hA hR z).cauchySeq
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hc (ε / (|t| + 1)) (by positivity)
  refine ⟨N, fun m hm n hn => ?_⟩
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
  (hS : ∀ t y, Tendsto (fun n => exp (t • yosida hA hR n) y) atTop (𝓝 (S t y)))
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
  exact tendsto_const_nhds.congr fun n =>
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
  have h2 : Tendsto (fun n => exp (s • yosida hA hR n) (exp (t • yosida hA hR n) y - S t y))
      atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h3 := tendsto_zero_iff_norm_tendsto_zero.1 (tendsto_sub_nhds_zero_iff.2 (hS t y))
    exact h3.congr fun n => ((yosida_skewAdjoint hA hR n).norm_exp_smul_apply s _).symm
  have h4 := h2.add (hS s (S t y))
  rw [zero_add] at h4
  exact h4.congr fun n => (h1 n).symm

/-- Uniform-in-`t` estimate: `‖exp (t • B n) y - S t y‖ ≤ 2 ‖y - w‖ + |t| ‖B n w - A w‖`
for every `w ∈ D`. -/
theorem norm_exp_yosida_sub_limit_le (n : ℕ) (t : ℝ) (y : E) {w : E} (hw : w ∈ D) :
    ‖exp (t • yosida hA hR n) y - S t y‖
      ≤ 2 * ‖y - w‖ + |t| * ‖yosida hA hR n w - A ⟨w, hw⟩‖ := by
  have hw1 : ‖exp (t • yosida hA hR n) w - S t w‖ ≤ |t| * ‖yosida hA hR n w - A ⟨w, hw⟩‖ := by
    refine le_of_tendsto_of_tendsto (b := atTop)
      (f := fun m => ‖exp (t • yosida hA hR n) w - exp (t • yosida hA hR m) w‖)
      (g := fun m => |t| * ‖yosida hA hR n w - yosida hA hR m w‖) ?_ ?_
      (Eventually.of_forall fun m => ?_)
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
    TendstoLocallyUniformly (fun n t => exp (t • yosida hA hR n) (y n)) (fun t => S t y₀)
      atTop := by
  rw [tendstoLocallyUniformly_iff_forall_isCompact]
  intro K hK
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨T, hT⟩ := hK.isBounded.subset_closedBall 0
  obtain ⟨w, hw, hyw⟩ := (dense_domain hA hR).exists_dist_lt y₀ (by positivity : (0:ℝ) < ε / 8)
  rw [dist_eq_norm] at hyw
  have h1 : Tendsto (fun n => T * ‖yosida hA hR n w - A ⟨w, hw⟩‖) atTop (𝓝 0) := by
    have := ((tendsto_sub_nhds_zero_iff.2 (tendsto_yosida hA hR ⟨w, hw⟩)).norm).const_mul T
    simpa using this
  have h2 : Tendsto (fun n => ‖y n - y₀‖) atTop (𝓝 0) :=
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

/-- The map `fun t => S t y` is continuous. -/
theorem continuous_limit (y : E) : Continuous fun t => S t y :=
  (tendstoLocallyUniformly_exp_yosida hA hR hS (tendsto_const_nhds (x := y))).continuous
    (Eventually.of_forall fun n => continuous_exp_smul_apply (yosida hA hR n) y).frequently

/-- The derivative identity `d/dt S t z = S t (A z)` for `z ∈ D`. -/
theorem hasDerivAt_limit (t : ℝ) (z : D) :
    HasDerivAt (fun t => S t (z : E)) (S t (A z)) t := by
  have hf' := tendstoLocallyUniformly_exp_yosida hA hR hS (tendsto_yosida hA hR z)
  exact hasDerivAt_of_tendstoLocallyUniformlyOn isOpen_univ hf'.tendstoLocallyUniformlyOn
    (Eventually.of_forall fun n t _ => hasDerivAt_exp_smul_apply (yosida hA hR n) (z : E) t)
    (fun t _ => hS t z) (Set.mem_univ t)

omit [CompleteSpace E] in
/-- `S t` commutes with the resolvents. -/
theorem resolvent_limit {lam : ℝ} (hlam : lam ≠ 0) (t : ℝ) (y : E) :
    resolvent hA hR lam hlam (S t y) = S t (resolvent hA hR lam hlam y) := by
  refine tendsto_nhds_unique ?_ (hS t (resolvent hA hR lam hlam y))
  have h1 : Tendsto (fun n => resolvent hA hR lam hlam (exp (t • yosida hA hR n) y)) atTop
      (𝓝 (resolvent hA hR lam hlam (S t y))) :=
    ((resolvent hA hR lam hlam).continuous.tendsto _).comp (hS t y)
  refine h1.congr fun n => ?_
  have hc : Commute (exp (t • yosida hA hR n)) (resolvent hA hR lam hlam) :=
    ((commute_yosida_resolvent hA hR n hlam).smul_left t).exp_left
  exact congrArg (fun T : E →L[ℝ] E => T y) hc.eq.symm

omit [CompleteSpace E] in
/-- Invariance of `D` and commutation with `A`: `S t z ∈ D`, `A (S t z) = S t (A z)`. -/
theorem limit_mem (t : ℝ) (z : D) : ∃ hz : S t z ∈ D, A ⟨S t z, hz⟩ = S t (A z) := by
  set u : D := resolventD hA hR 1 one_ne_zero (S t ((1 : ℝ) • (z : E) - A z)) with hu
  have hu1 : (u : E) = S t z := by
    rw [hu, ← resolvent_apply, resolvent_limit hA hR hS one_ne_zero, resolvent_shift]
  have hu2 : (1 : ℝ) • (u : E) - A u = S t ((1 : ℝ) • (z : E) - A z) :=
    shift_resolventD hA hR one_ne_zero _
  have hmem : S t z ∈ D := by rw [← hu1]; exact u.2
  refine ⟨hmem, ?_⟩
  have heq : (⟨S t z, hmem⟩ : D) = u := Subtype.ext hu1.symm
  rw [heq]
  rw [one_smul, hu1, map_sub, map_smul, one_smul] at hu2
  exact sub_right_inj.mp hu2

end Construction

/-! ### Stone's theorem -/

/-- A strongly continuous one-parameter group of isometries. -/
structure IsIsometryGroup (S : ℝ → E →L[ℝ] E) : Prop where
  /-- `S 0` equals one. -/
  map_zero : S 0 = 1
  /-- For every `s t`, `S (s + t)` equals `S s * S t`. -/
  map_add : ∀ s t, S (s + t) = S s * S t
  /-- For every `t z`, the norm of `S t z` equals the norm of `z`. -/
  norm_apply : ∀ t z, ‖S t z‖ = ‖z‖
  /-- For every `z`, the map `fun t => S t z` is continuous. -/
  continuous_apply : ∀ z, Continuous fun t => S t z

/-- `S` is generated by `A` on `D`: `D` is invariant, `A (S t z) = S t (A z)` and
`d/dt S t z = S t (A z)` for `z ∈ D`. -/
structure IsGeneratedBy {D : Submodule ℝ E} (S : ℝ → E →L[ℝ] E) (A : D →ₗ[ℝ] E) : Prop where
  /-- For every `(t : ℝ) (z : D)`, `S t z` belongs to `D`. -/
  mem : ∀ (t : ℝ) (z : D), S t z ∈ D
  /-- For every `(t : ℝ) (z : D)`, `A ⟨S t z, mem t z⟩` equals `S t (A z)`. -/
  map_apply : ∀ (t : ℝ) (z : D), A ⟨S t z, mem t z⟩ = S t (A z)
  /-- For every `(t : ℝ) (z : D)`, the derivative of `fun s => S s (z : E)` at `t` is `S t (A z)`.
  -/
  hasDerivAt : ∀ (t : ℝ) (z : D), HasDerivAt (fun s => S s (z : E)) (S t (A z)) t

end

end StoneTheorem
end

section
-- Adapted from reference `PDE/Methods/Semigroup/WaveGeneratorEnergySpace.lean`
/-!
# The first-order wave operator on the energy space (semigroup method for `uₜₜ + Lu = 0`)

Abstract setting of the semigroup method for the abstract wave equation `uₜₜ + Lu = 0`
(Evans §7.4, Pazy, USTC 2019 honors final Q4): `V ⊂ H` are real Hilbert spaces with a bounded
inclusion `ι : V →L H`, and `B : V →L V →L ℝ` is a bounded, symmetric, coercive bilinear form
on `V` (`β ‖v‖² ≤ B(v,v)`). The operator `L` associated with `B` is defined weakly:

* `IsFormOperatorAt B ι u w` — `w ∈ H` is `L u`: `B(u, φ) = (w, ι φ)_H` for all `φ ∈ V`
  (the representation `b(u,v) = (Bu, v)_H`, `u ∈ D(B)`, `v ∈ V`);
* `formOperatorDomain B ι` — the domain `D(L) = {u ∈ V : ∃ w, B(u,·) = (w, ι·)_H}` (a submodule);
* `energyInner B` — the energy inner product `⟨(u,v),(φ,ψ)⟩ = B(u,φ) + (v,ψ)_H` on `V × H`;
  coercive with respect to the product norm (`energyInner_self_ge`);
* the first-order wave operator `𝒜(u,v) = (v, −Lu)`, `D(𝒜) = D(L) × V`, is **skew-symmetric**
  for the energy inner product (`energyInner_wave_skew`, `energyInner_wave_self`);
* **range condition**: for every `λ ∈ ℝ` and `(F,G) ∈ V × H` the equation
  `(λ − 𝒜)(u,v) = (F,G)`, i.e. `λu − v = F`, `λ ι v + L u = G`, has a solution in `D(𝒜)`
  (`exists_wave_resolvent`), by Lax–Milgram for the coercive form `B + λ² (ι·, ι·)_H`.

Together these are the hypotheses of Stone's theorem (`𝒜` skew-adjoint, equivalently
skew-symmetric with `Ran(λ ± 𝒜) = 𝓗`), the remaining step of the semigroup method.
-/

open scoped InnerProductSpace

namespace WaveSemigroup

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- `w = L u` weakly: `B(u, φ) = (w, ι φ)_H` for every `φ ∈ V`. -/
def IsFormOperatorAt (B : V →L[ℝ] V →L[ℝ] ℝ) (ι : V →L[ℝ] H) (u : V) (w : H) : Prop :=
  ∀ φ : V, B u φ = ⟪w, ι φ⟫_ℝ

namespace IsFormOperatorAt

variable {B : V →L[ℝ] V →L[ℝ] ℝ} {ι : V →L[ℝ] H}

end IsFormOperatorAt

/-- The energy inner product `⟨(u,v),(φ,ψ)⟩ = B(u,φ) + (v,ψ)_H` on `V × H` (source (8)). -/
noncomputable def energyInner (B : V →L[ℝ] V →L[ℝ] ℝ) (z w : V × H) : ℝ :=
  B z.1 w.1 + ⟪z.2, w.2⟫_ℝ

/-- If `∀ u v, B u v = B v u`, then `energyInner B` is symmetric in its last two arguments. -/
theorem energyInner_symm {B : V →L[ℝ] V →L[ℝ] ℝ} (hsymm : ∀ u v, B u v = B v u) (z w : V × H) :
    energyInner B z w = energyInner B w z := by
  unfold energyInner; rw [hsymm, real_inner_comm]

/-- Coercivity of the energy inner product: `min β 1 (‖u‖² + ‖v‖²) ≤ ⟨(u,v),(u,v)⟩`. -/
theorem energyInner_self_ge {B : V →L[ℝ] V →L[ℝ] ℝ} {β : ℝ}
    (hcoer : ∀ v : V, β * ‖v‖ ^ 2 ≤ B v v) (z : V × H) :
    min β 1 * (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) ≤ energyInner B z z := by
  unfold energyInner
  have h1 := hcoer z.1
  have h2 : ⟪z.2, z.2⟫_ℝ = ‖z.2‖ ^ 2 := real_inner_self_eq_norm_sq z.2
  have hm1 : min β 1 ≤ β := min_le_left _ _
  have hm2 : min β 1 ≤ 1 := min_le_right _ _
  have hn1 : 0 ≤ ‖z.1‖ ^ 2 := sq_nonneg _
  have hn2 : 0 ≤ ‖z.2‖ ^ 2 := sq_nonneg _
  nlinarith [mul_le_mul_of_nonneg_right hm1 hn1, mul_le_mul_of_nonneg_right hm2 hn2]

/-! ### The first-order wave operator `𝒜(u,v) = (v, −Lu)` on `D(𝒜) = D(L) × V` -/

/-- The bounded bilinear form `(u, φ) ↦ (ι u, ι φ)_H` on `V` induced by the inclusion `ι`. -/
noncomputable def inclusionForm (ι : V →L[ℝ] H) : V →L[ℝ] V →L[ℝ] ℝ :=
  (innerSL ℝ : H →L[ℝ] H →L[ℝ] ℝ).bilinearComp ι ι

/-- `inclusionForm ι u φ` equals `⟪ι u, ι φ⟫_ℝ`. -/
theorem inclusionForm_apply (ι : V →L[ℝ] H) (u φ : V) : inclusionForm ι u φ = ⟪ι u, ι φ⟫_ℝ := rfl

/-- The shifted form `B_λ(u, φ) = B(u, φ) + λ² (ι u, ι φ)_H`. -/
noncomputable def shiftedForm (B : V →L[ℝ] V →L[ℝ] ℝ) (ι : V →L[ℝ] H) (lam : ℝ) :
    V →L[ℝ] V →L[ℝ] ℝ :=
  B + (lam ^ 2) • inclusionForm ι

/-- `shiftedForm B ι lam u φ` equals `B u φ + lam ^ 2 * ⟪ι u, ι φ⟫_ℝ`. -/
theorem shiftedForm_apply (B : V →L[ℝ] V →L[ℝ] ℝ) (ι : V →L[ℝ] H) (lam : ℝ) (u φ : V) :
    shiftedForm B ι lam u φ = B u φ + lam ^ 2 * ⟪ι u, ι φ⟫_ℝ := by
  simp [shiftedForm, inclusionForm_apply]

/-- **Range condition for the wave operator** (source (11)–(12)): for every `λ ∈ ℝ`,
`F ∈ V`, `G ∈ H` there are `u ∈ D(L)` (with `Lu = w`) and `v ∈ V` solving
`λu − v = F`, `λ ι v + L u = G`, i.e. `(λ − 𝒜)(u,v) = (F,G)`. (Taking `λ < 0` gives the range
condition for `λ + 𝒜`.) -/
theorem exists_wave_resolvent [CompleteSpace V] {B : V →L[ℝ] V →L[ℝ] ℝ} (ι : V →L[ℝ] H)
    {β : ℝ} (hβ : 0 < β)
    (hcoer : ∀ v : V, β * ‖v‖ ^ 2 ≤ B v v) (lam : ℝ) (F : V) (G : H) :
    ∃ (u v : V) (w : H), IsFormOperatorAt B ι u w ∧ lam • u - v = F ∧ lam • ι v + w = G := by
  have hcoer' : ∀ v : V, β * ‖v‖ ^ 2 ≤ shiftedForm B ι lam v v := fun v => by
    rw [shiftedForm_apply, real_inner_self_eq_norm_sq]
    have : 0 ≤ lam ^ 2 * ‖ι v‖ ^ 2 := by positivity
    linarith [hcoer v]
  set ℓ : V →L[ℝ] ℝ := (innerSL ℝ (G + lam • ι F)).comp ι with hℓ
  obtain ⟨u, hu, -⟩ := Elliptic.laxMilgram_of_coercive (shiftedForm B ι lam) hβ hcoer' ℓ
  refine ⟨u, lam • u - F, G - lam • ι (lam • u - F), fun φ => ?_, by abel, by abel⟩
  have h := hu φ
  rw [shiftedForm_apply] at h
  have hℓφ : ℓ φ = ⟪G, ι φ⟫_ℝ + lam * ⟪ι F, ι φ⟫_ℝ := by
    simp [hℓ]
  rw [hℓφ] at h
  simp only [map_sub, map_smul, inner_sub_left, inner_smul_left, RCLike.conj_to_real]
  linarith

end WaveSemigroup
end

section
-- Adapted from reference `PDE/Methods/Semigroup/WaveEnergySpaceStone.lean`
/-!
# The energy space as a Hilbert space and the semigroup solution of `uₜₜ + Lu = 0`

Step 3 of the semigroup method for the abstract wave equation (Evans §7.4, USTC 2019 honors
final Q4), completing `PDE/Methods/Semigroup/WaveGeneratorEnergySpace.lean`.

* `CoerciveSymmForm V` — a bounded symmetric coercive bilinear form `B` on a real Hilbert space
  `V` together with a coercivity constant `β > 0`, `β ‖v‖² ≤ B(v,v)`.
* `EnergySpace 𝔅 H` — the energy space `𝓗 = V × H` with the energy inner product
  `⟨(u,v),(φ,ψ)⟩ = B(u,φ) + (v,ψ)_H` (`WaveSemigroup.energyInner`); it is a real Hilbert space
  (`InnerProductSpace.Core` + completeness transported from `V × H` through the bounded identity
  `equivProd`), `‖(u,v)‖² = B(u,u) + ‖v‖²` (`norm_sq_eq`).
* `waveDomain 𝔅 ι = D(L) × ι(V)` and the first-order wave operator `waveOp 𝔅 ι hι hd`,
  `𝒜(u, ι v) = (v, −Lu)`, a linear map `D(𝒜) →ₗ[ℝ] 𝓗` (well defined because `ι` is injective
  with dense range, so `v` and `Lu` are unique); it is **skew-symmetric**
  (`waveOp_skewSymmetric`) and satisfies the **range condition** `Ran(λ − 𝒜) = 𝓗` for all
  `λ ≠ 0` (`waveOp_hasResolventRange`, from `exists_wave_resolvent`).
* **Stone's theorem** (`StoneTheorem.stone`) gives the isometry group `S t = e^{t𝒜}`;
  `exists_energy_solution` shows that `(u(t), v(t)) = S t (f, g)` is an energy solution of
  `uₜₜ + Lu = 0`, `u(0) = f`, `uₜ(0) = g`: `u, v` continuous, `d/dt ι u = v`,
  `d/dt (v, ι φ)_H = −B(u, φ)` for all `φ ∈ V`, and the energy law
  `‖v(t)‖² + B(u(t),u(t)) = ‖g‖² + B(f,f)`.

  The verification for general data `(f,g) ∈ 𝓗` does not need an approximation argument:
  writing `(f,g) = w − 𝒜 w` with `w ∈ D(𝒜)` (range condition at `λ = 1`), the orbit
  `S t (f,g) = S t w − S t (𝒜 w)` is expressed through the differentiable orbit `S t w` of a
  domain element and `𝒜 (S t w) = S t (𝒜 w)`, and the identities `ι (𝒜 z).1 = z.2`,
  `(−(𝒜 z).2, ι φ) = B(z.1, φ)` on `D(𝒜)` give the two derivative identities directly.
-/

open scoped InnerProductSpace
open Filter Topology

end


end Library
