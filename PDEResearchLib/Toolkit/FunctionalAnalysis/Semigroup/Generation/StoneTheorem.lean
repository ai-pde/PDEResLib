import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Module
import PDEResearchLib.Toolkit.DeclarationCompatibility
import PDEResearchLib.Toolkit.FunctionalAnalysis.Library.WaveSemigroup
import PDEResearchLib.Toolkit.FunctionalAnalysis.ResolventIdentities

/-!
# Stone's theorem for skew-symmetric operators on a real Hilbert space

Let `E` be a real Hilbert space, `D ⊆ E` a submodule and `A : D →ₗ[ℝ] E` a linear operator which
is **skew-symmetric** (`⟪A z, w⟫ = -⟪z, A w⟫` for `z, w ∈ D`) and satisfies the **range
condition** `Ran (λ - A) = E` for every `λ ≠ 0` (this is `Ran (λ ∓ A) = E` for all `λ > 0`; it is
what the Lax–Milgram step of the semigroup method for the wave equation provides, see
`WaveSemigroup.exists_wave_resolvent`). Then `A` generates a strongly continuous one-parameter
group of isometries `S : ℝ → E →L[ℝ] E` (`IsSkewSymmetric.exists_isIsometryGroup_isGeneratedBy`):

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
def IsSkewAdjointCLM (K : E →L[ℝ] E) : Prop :=
  toolkit_unfold% (_root_.Library.StoneTheorem.IsSkewAdjointCLM K)

namespace IsSkewAdjointCLM

variable {K L : E →L[ℝ] E}

end IsSkewAdjointCLM

variable [CompleteSpace E]

/-- The algebra of bounded operators as a normed `ℚ`-algebra (needed by
`NormedSpace.exp_add_of_commute`). -/
local instance : NormedAlgebra ℚ (E →L[ℝ] E) :=
  toolkit_unfold% (_root_.Library.StoneTheorem.instNormedAlgebraRatContinuousLinearMapRealId_pDEResearchLib)

/-- The group law `exp ((s + t) • K) = exp (s • K) * exp (t • K)`. -/
theorem exp_smul_add (K : E →L[ℝ] E) (s t : ℝ) :
    exp ((s + t) • K) = exp (s • K) * exp (t • K) :=
  _root_.Library.StoneTheorem.exp_smul_add K s t

namespace IsSkewAdjointCLM

variable {K L : E →L[ℝ] E}

/-- `exp (t • K)` is an isometry for skew-adjoint `K`. -/
theorem norm_exp_smul_apply (hK : IsSkewAdjointCLM K) (t : ℝ) (z : E) :
    ‖exp (t • K) z‖ = ‖z‖ :=
  _root_.Library.StoneTheorem.IsSkewAdjointCLM.norm_exp_smul_apply hK t z

/-- If `K` is skew-adjoint, then the norm of `exp (t • K)` is bounded above by `1`. -/
theorem opNorm_exp_smul_le (hK : IsSkewAdjointCLM K) (t : ℝ) : ‖exp (t • K)‖ ≤ 1 :=
  _root_.Library.StoneTheorem.IsSkewAdjointCLM.opNorm_exp_smul_le hK t

/-- For commuting skew-adjoint `K`, `L`: `‖exp (t • K) z - exp (t • L) z‖ ≤ |t| ‖K z - L z‖`. -/
theorem norm_exp_smul_sub_exp_smul_le (hK : IsSkewAdjointCLM K) (hL : IsSkewAdjointCLM L)
    (hKL : Commute K L) (t : ℝ) (z : E) :
    ‖exp (t • K) z - exp (t • L) z‖ ≤ |t| * ‖K z - L z‖ :=
  _root_.Library.StoneTheorem.IsSkewAdjointCLM.norm_exp_smul_sub_exp_smul_le hK hL hKL t z

end IsSkewAdjointCLM

/-! ### Strong limits of uniformly bounded operator sequences -/

omit [CompleteSpace E] in
/-- A pointwise Cauchy, uniformly bounded sequence on a dense set is pointwise Cauchy on the
whole space. -/
theorem cauchySeq_apply_of_dense {T : ℕ → E →L[ℝ] E} {C : ℝ} (hT : ∀ n, ‖T n‖ ≤ C) {s : Set E}
    (hs : Dense s) (h : ∀ z ∈ s, CauchySeq fun n => T n z) (y : E) :
    CauchySeq fun n => T n y :=
  _root_.Library.StoneTheorem.cauchySeq_apply_of_dense hT hs h y

/-- The strong limit of a pointwise Cauchy, uniformly bounded sequence of operators is a bounded
operator. -/
theorem exists_strongLimit {T : ℕ → E →L[ℝ] E} {C : ℝ} (hT : ∀ n, ‖T n‖ ≤ C)
    (h : ∀ y, CauchySeq fun n => T n y) :
    ∃ T' : E →L[ℝ] E, ∀ y, Tendsto (fun n => T n y) atTop (𝓝 (T' y)) :=
  _root_.Library.StoneTheorem.exists_strongLimit hT h

/-! ### Skew-symmetric operators with the range condition: resolvents -/

section Unbounded

variable {D : Submodule ℝ E}

omit [CompleteSpace E] in
/-- `A : D →ₗ[ℝ] E` is skew-symmetric: `⟪A z, w⟫ = -⟪z, A w⟫` for `z, w ∈ D`. -/
def IsSkewSymmetric (A : D →ₗ[ℝ] E) : Prop :=
  toolkit_unfold% (_root_.Library.StoneTheorem.IsSkewSymmetric A)

omit [CompleteSpace E] in
/-- The range condition `Ran (λ - A) = E` for every `λ ≠ 0`. -/
def HasResolventRange (A : D →ₗ[ℝ] E) : Prop :=
  toolkit_unfold% (_root_.Library.StoneTheorem.HasResolventRange A)

variable {A : D →ₗ[ℝ] E}

omit [CompleteSpace E] in
/-- The operator `λ - A : D →ₗ[ℝ] E`. -/
def shift (A : D →ₗ[ℝ] E) (lam : ℝ) : D →ₗ[ℝ] E :=
  toolkit_unfold% (_root_.Library.StoneTheorem.shift A lam)

variable (hA : IsSkewSymmetric A) (hR : HasResolventRange A)
include hA hR

omit [CompleteSpace E] in
/-- The resolvent `R λ = (λ - A)⁻¹` as a bounded operator on `E`. -/
def resolvent (lam : ℝ) (hlam : lam ≠ 0) : E →L[ℝ] E :=
  toolkit_unfold% (@_root_.Library.StoneTheorem.resolvent E _ _ D A hA hR lam hlam)

omit [CompleteSpace E] in
/-- Resolvent identity: `(μ - λ) R λ R μ y = R λ y - R μ y`. -/
theorem resolvent_identity {lam mu : ℝ} (hlam : lam ≠ 0) (hmu : mu ≠ 0) (y : E) :
    (mu - lam) • resolvent hA hR lam hlam (resolvent hA hR mu hmu y)
      = resolvent hA hR lam hlam y - resolvent hA hR mu hmu y :=
  @_root_.Library.StoneTheorem.resolvent_identity E _ _ D A hA hR lam mu hlam hmu y

omit [CompleteSpace E] in
/-- Resolvents commute. -/
theorem commute_resolvent {lam mu : ℝ} (hlam : lam ≠ 0) (hmu : mu ≠ 0) :
    Commute (resolvent hA hR lam hlam) (resolvent hA hR mu hmu) :=
  @_root_.Library.StoneTheorem.commute_resolvent E _ _ D A hA hR lam mu hlam hmu

omit [CompleteSpace E] in
/-- `(R λ)* = -R (-λ)`: `⟪R λ y, w⟫ = -⟪y, R μ w⟫` when `μ = -λ`. -/
theorem inner_resolvent {lam mu : ℝ} (hlam : lam ≠ 0) (hmu : mu ≠ 0) (hlm : mu = -lam) (y w : E) :
    ⟪resolvent hA hR lam hlam y, w⟫_ℝ = -⟪y, resolvent hA hR mu hmu w⟫_ℝ :=
  @_root_.Library.StoneTheorem.inner_resolvent E _ _ D A hA hR lam mu hlam hmu hlm y w

/-- `D` is dense in `E`: `D^⊥ = 0` because `y ⊥ D` and `y = (1 - A) z` force `z = 0`. -/
theorem dense_domain : Dense (D : Set E) :=
  @_root_.Library.StoneTheorem.dense_domain E _ _ _ D A hA hR

end Unbounded

/-! ### The approximating groups `exp (t • B n)` and their strong limit -/

section Construction

variable {D : Submodule ℝ E} {A : D →ₗ[ℝ] E} (hA : IsSkewSymmetric A) (hR : HasResolventRange A)
include hA hR

/-- `μₙ R μₙ y → y` whenever `|μₙ| → ∞`. -/
theorem tendsto_smul_resolvent {mu : ℕ → ℝ} (hmu : ∀ n, mu n ≠ 0)
    (hlim : Tendsto (fun n => |mu n|) atTop atTop) (y : E) :
    Tendsto (fun n => mu n • resolvent hA hR (mu n) (hmu n) y) atTop (𝓝 y) :=
  @_root_.Library.StoneTheorem.tendsto_smul_resolvent E _ _ _ D A hA hR mu hmu hlim y

/-- The bounded skew-adjoint approximants `B n = ((n+1)²/2) (R (n+1) + R (-(n+1)))`. -/
def yosida (n : ℕ) : E →L[ℝ] E :=
  toolkit_unfold% (@_root_.Library.StoneTheorem.yosida E _ _ D A hA hR n)

omit [CompleteSpace E] in
/-- `yosida hA hR n` is skew-adjoint. -/
theorem yosida_skewAdjoint (n : ℕ) : IsSkewAdjointCLM (yosida hA hR n) :=
  @_root_.Library.StoneTheorem.yosida_skewAdjoint E _ _ D A hA hR n

/-- `B n z → A z` for `z ∈ D`. -/
theorem tendsto_yosida (z : D) : Tendsto (fun n => yosida hA hR n z) atTop (𝓝 (A z)) :=
  @_root_.Library.StoneTheorem.tendsto_yosida E _ _ _ D A hA hR z

/-- The approximating orbits are Cauchy on `D`. -/
theorem cauchySeq_exp_yosida (t : ℝ) (z : D) :
    CauchySeq fun n => exp (t • yosida hA hR n) (z : E) :=
  @_root_.Library.StoneTheorem.cauchySeq_exp_yosida E _ _ _ D A hA hR t z

/-! #### Properties of a strong limit `S` of `exp (t • B n)` -/

variable {S : ℝ → E →L[ℝ] E}
  (hS : ∀ t y, Tendsto (fun n => exp (t • yosida hA hR n) y) atTop (𝓝 (S t y)))
include hS

omit [CompleteSpace E] in
/-- `S 0` equals one. -/
theorem limit_zero : S 0 = 1 :=
  @_root_.Library.StoneTheorem.limit_zero E _ _ D A hA hR S hS

/-- The norm of `S t y` equals the norm of `y`. -/
theorem limit_norm (t : ℝ) (y : E) : ‖S t y‖ = ‖y‖ :=
  @_root_.Library.StoneTheorem.limit_norm E _ _ _ D A hA hR S hS t y

/-- `S (s + t)` equals `S s * S t`. -/
theorem limit_add (s t : ℝ) : S (s + t) = S s * S t :=
  @_root_.Library.StoneTheorem.limit_add E _ _ _ D A hA hR S hS s t

/-- The map `fun t => S t y` is continuous. -/
theorem continuous_limit (y : E) : Continuous fun t => S t y :=
  @_root_.Library.StoneTheorem.continuous_limit E _ _ _ D A hA hR S hS y

/-- The derivative identity `d/dt S t z = S t (A z)` for `z ∈ D`. -/
theorem hasDerivAt_limit (t : ℝ) (z : D) :
    HasDerivAt (fun t => S t (z : E)) (S t (A z)) t :=
  @_root_.Library.StoneTheorem.hasDerivAt_limit E _ _ _ D A hA hR S hS t z

omit [CompleteSpace E] in
/-- Invariance of `D` and commutation with `A`: `S t z ∈ D`, `A (S t z) = S t (A z)`. -/
theorem limit_mem (t : ℝ) (z : D) : ∃ hz : S t z ∈ D, A ⟨S t z, hz⟩ = S t (A z) :=
  @_root_.Library.StoneTheorem.limit_mem E _ _ D A hA hR S hS t z

end Construction

/-! ### Stone's theorem -/

/-- A strongly continuous one-parameter group of isometries. -/
structure IsIsometryGroup (S : ℝ → E →L[ℝ] E) : Prop where
  /-- `S 0` equals one. -/
  map_zero : toolkit_field% (@_root_.Library.StoneTheorem.IsIsometryGroup.mk E _ _ S)
  /-- For every `s t`, `S (s + t)` equals `S s * S t`. -/
  map_add : toolkit_field% (@_root_.Library.StoneTheorem.IsIsometryGroup.mk E _ _ S map_zero)
  /-- For every `t z`, the norm of `S t z` equals the norm of `z`. -/
  norm_apply : toolkit_field% (@_root_.Library.StoneTheorem.IsIsometryGroup.mk E _ _ S map_zero map_add)
  /-- For every `z`, the map `fun t => S t z` is continuous. -/
  continuous_apply : toolkit_field% (@_root_.Library.StoneTheorem.IsIsometryGroup.mk E _ _ S map_zero map_add norm_apply)

/-- `S` is generated by `A` on `D`: `D` is invariant, `A (S t z) = S t (A z)` and
`d/dt S t z = S t (A z)` for `z ∈ D`. -/
structure IsGeneratedBy {D : Submodule ℝ E} (S : ℝ → E →L[ℝ] E) (A : D →ₗ[ℝ] E) : Prop where
  /-- For every `(t : ℝ) (z : D)`, `S t z` belongs to `D`. -/
  mem : toolkit_field% (@_root_.Library.StoneTheorem.IsGeneratedBy.mk E _ _ D S A)
  /-- For every `(t : ℝ) (z : D)`, `A ⟨S t z, mem t z⟩` equals `S t (A z)`. -/
  map_apply : toolkit_field% (@_root_.Library.StoneTheorem.IsGeneratedBy.mk E _ _ D S A mem)
  /-- For every `(t : ℝ) (z : D)`, the derivative of `fun s => S s (z : E)` at `t` is `S t (A z)`.
  -/
  hasDerivAt : toolkit_field% (@_root_.Library.StoneTheorem.IsGeneratedBy.mk E _ _ D S A mem map_apply)

/-- **Stone's theorem** (skew-symmetric form / Lumer–Phillips for isometry groups): a
skew-symmetric operator `A : D →ₗ[ℝ] E` on a real Hilbert space with `Ran (λ - A) = E` for all
`λ ≠ 0` generates a strongly continuous group of isometries `S` with `S t z ∈ D`,
`A (S t z) = S t (A z)` and `d/dt S t z = S t (A z)` for `z ∈ D`. -/
theorem IsSkewSymmetric.exists_isIsometryGroup_isGeneratedBy {D : Submodule ℝ E}
    {A : D →ₗ[ℝ] E} (hA : IsSkewSymmetric A) (hR : HasResolventRange A) :
    ∃ S : ℝ → E →L[ℝ] E, IsIsometryGroup S ∧ IsGeneratedBy S A := by
  have hcs : ∀ t y, CauchySeq fun n => exp (t • yosida hA hR n) y := fun t y =>
    cauchySeq_apply_of_dense (T := fun n => exp (t • yosida hA hR n)) (C := 1)
      (fun n => (yosida_skewAdjoint hA hR n).opNorm_exp_smul_le t) (dense_domain hA hR)
      (fun z hz => cauchySeq_exp_yosida hA hR t ⟨z, hz⟩) y
  have hex : ∀ t, ∃ T' : E →L[ℝ] E,
      ∀ y, Tendsto (fun n => exp (t • yosida hA hR n) y) atTop (𝓝 (T' y)) := fun t =>
    exists_strongLimit (fun n => (yosida_skewAdjoint hA hR n).opNorm_exp_smul_le t) (hcs t)
  choose S hS using hex
  exact ⟨S, ⟨limit_zero hA hR hS, limit_add hA hR hS, limit_norm hA hR hS,
    continuous_limit hA hR hS⟩,
    ⟨fun t z => (limit_mem hA hR hS t z).1, fun t z => (limit_mem hA hR hS t z).2,
      hasDerivAt_limit hA hR hS⟩⟩

end

end StoneTheorem

-- Keep the generated equation and congruence lemmas available to importers.
toolkit_realize
  StoneTheorem.resolvent.congr_simp
  StoneTheorem.shift.eq_1
  StoneTheorem.yosida.congr_simp
  StoneTheorem.yosida.eq_1
