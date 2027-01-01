import PDEResLib.Toolkit.FunctionalAnalysis.SpectralTheory.RieszSchauder
import Mathlib.Analysis.Meromorphic.Basic
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Normed.Module.Complemented
import Mathlib.Analysis.LocallyConvex.HahnBanach
import Mathlib.Analysis.Normed.Operator.Compact.FiniteDimension

/-!
# The analytic Fredholm theorem

Let `Ω ⊆ ℂ` be open and connected and `F : ℂ → (X →L[ℂ] X)` analytic on `Ω` with every `F z`
compact. Then either `1 − F z` is invertible for no `z ∈ Ω`, or it is invertible except on a set
that is finite in every compact subset of `Ω`; in the second case `z ↦ (1 − F z)⁻¹` is meromorphic
on `Ω` and its residues have finite rank.

## Main statements

* `forall_not_isUnit_one_sub_or_meromorphicOn_inverse`: the dichotomy, with meromorphy of the
  inverse;
* `finiteDimensional_range_circleIntegral_inverse`: the residues have finite rank.

## Proof

No finite-rank approximation of compact operators is used (it fails in general Banach spaces).
At `z₁ ∈ Ω`, let `N = ker (K − 1)ᵐ` with `K = F z₁` and `m` the ascent
(`RieszSchauder.exists_ascent`). A projection `Q = ∑ cᵢ ⊗ eᵢ` onto the finite-dimensional space `N`
(with independent `eᵢ`) makes `1 − K + Q` injective, hence invertible by the Fredholm alternative,
and then `M z = 1 − F z + Q` is invertible near `z₁`
(`AnalyticFredholmAux.exists_frk_isUnit`). Then `1 − F z = M z − Q` is invertible iff the analytic
`k × k` determinant `d z = det (1 − (cᵢ (M z)⁻¹ eⱼ))` is nonzero, and the adjugate formula gives
`(1 − F z)⁻¹ = (M z)⁻¹ + (d z)⁻¹ • B z` with `B` analytic of rank at most `k`
(`AnalyticFredholmAux.LocalData`). Isolated zeros of `d` and connectedness of `Ω` give the global
dichotomy; a Taylor expansion with iterated `dslope` remainder and Cauchy's theorem show that the
circle integrals have range in a fixed finite-dimensional span.
-/

open Filter Topology Matrix

noncomputable section

namespace Spectral

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

namespace AnalyticFredholmAux

variable {k : ℕ} (c : Fin k → X →L[ℂ] ℂ) (e : Fin k → X)

/-- The finite-rank operator `x ↦ ∑ i, c i x • e i`. -/
def frk : X →L[ℂ] X := ∑ i, (c i).smulRight (e i)

/-- `frk c e x` expands as the sum `∑ i, c i x • e i`. -/
theorem frk_apply (x : X) : frk c e x = ∑ i, c i x • e i := by
  simp [frk]

/-- `v ↦ ∑ i, v i • e i`. -/
def lin (v : Fin k → ℂ) : X := ∑ i, v i • e i

/-- `lin e` preserves subtraction. -/
theorem lin_sub (v w : Fin k → ℂ) : lin e (v - w) = lin e v - lin e w := by
  simp [lin, sub_smul, Finset.sum_sub_distrib]

/-- The matrix `(c i (Minv (e j)))`. -/
def cmat (Minv : X →L[ℂ] X) : Matrix (Fin k) (Fin k) ℂ := Matrix.of fun i j ↦ c i (Minv (e j))

/-- `frk c e (∑ i, v i • Minv (e i))` equals `lin e (cmat c e Minv *ᵥ v)`. -/
theorem frk_sum_smul (Minv : X →L[ℂ] X) (v : Fin k → ℂ) :
    frk c e (∑ i, v i • Minv (e i)) = lin e (cmat c e Minv *ᵥ v) := by
  rw [frk_apply]
  simp only [lin, map_sum, map_smul]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  congr 1
  simp only [mulVec, dotProduct, cmat, Matrix.of_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

/-- `frk c e x` equals `lin e (fun j ↦ c j x)`. -/
theorem frk_apply_eq_lin (x : X) : frk c e x = lin e (fun j ↦ c j x) := frk_apply c e x

variable {c e}

/-- If `M * Minv = 1`, then `M (∑ i, v i • Minv (e i))` equals `lin e v`. -/
theorem apply_sum_smul {M Minv : X →L[ℂ] X} (h1 : M * Minv = 1) (v : Fin k → ℂ) :
    M (∑ i, v i • Minv (e i)) = lin e v := by
  simp only [map_sum, map_smul, lin]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 1
  exact DFunLike.congr_fun h1 _

/-- `∑ i, ∑ j, a i j • (w j • y i)` expands as the sum `∑ i, (a *ᵥ w) i • y i`. -/
theorem sum_double_smul (a : Matrix (Fin k) (Fin k) ℂ) (w : Fin k → ℂ) (y : Fin k → X) :
    ∑ i, ∑ j, a i j • (w j • y i) = ∑ i, (a *ᵥ w) i • y i := by
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [mulVec, dotProduct, Finset.sum_smul, smul_smul]

/-- The candidate inverse of `M − frk c e`. -/
def ginv (Minv : X →L[ℂ] X) (Ainv : Matrix (Fin k) (Fin k) ℂ) : X →L[ℂ] X :=
  Minv + ∑ i, ∑ j, Ainv i j • ((c j).smulRight (Minv (e i))).comp Minv

/-- `ginv (c := c) (e := e) Minv Ainv x` equals `Minv x + ∑ i, (Ainv *ᵥ fun j ↦ c j (Minv x)) i •
Minv (e i)`. -/
theorem ginv_apply (Minv : X →L[ℂ] X) (Ainv : Matrix (Fin k) (Fin k) ℂ) (x : X) :
    ginv (c := c) (e := e) Minv Ainv x =
      Minv x + ∑ i, (Ainv *ᵥ fun j ↦ c j (Minv x)) i • Minv (e i) := by
  rw [← sum_double_smul]
  simp [ginv]

/-- **Finite-rank perturbation of a unit: inverse formula.** -/
theorem isUnit_and_inverse {M Minv : X →L[ℂ] X} (h1 : M * Minv = 1) (h2 : Minv * M = 1)
    (hdet : (1 - cmat c e Minv).det ≠ 0) :
    IsUnit (M - frk c e) ∧
      Ring.inverse (M - frk c e) = ginv (c := c) (e := e) Minv (1 - cmat c e Minv)⁻¹ := by
  set A := 1 - cmat c e Minv with hA
  have hAu : IsUnit A.det := isUnit_iff_ne_zero.mpr hdet
  have hM : ∀ y, M (Minv y) = y := fun y ↦ DFunLike.congr_fun h1 y
  have hM' : ∀ y, Minv (M y) = y := fun y ↦ DFunLike.congr_fun h2 y
  have hAv : ∀ v : Fin k → ℂ, v - cmat c e Minv *ᵥ v = A *ᵥ v := fun v ↦ by
    rw [hA, sub_mulVec, one_mulVec]
  have hr : (M - frk c e) * ginv (c := c) (e := e) Minv A⁻¹ = 1 := by
    ext x
    change (M - frk c e) (ginv Minv A⁻¹ x) = x
    rw [ginv_apply, _root_.sub_apply, map_add, map_add, apply_sum_smul h1, hM, frk_sum_smul,
      frk_apply_eq_lin]
    have : A *ᵥ (A⁻¹ *ᵥ fun j ↦ c j (Minv x)) = fun j ↦ c j (Minv x) := by
      rw [mulVec_mulVec, mul_nonsing_inv _ hAu, one_mulVec]
    have h3 := lin_sub e (A⁻¹ *ᵥ fun j ↦ c j (Minv x))
      (cmat c e Minv *ᵥ (A⁻¹ *ᵥ fun j ↦ c j (Minv x)))
    rw [hAv, this] at h3
    rw [show x + lin e (A⁻¹ *ᵥ fun j ↦ c j (Minv x)) -
        (lin e (fun j ↦ c j (Minv x)) + lin e (cmat c e Minv *ᵥ (A⁻¹ *ᵥ fun j ↦ c j (Minv x))))
        = x + (lin e (A⁻¹ *ᵥ fun j ↦ c j (Minv x)) -
          lin e (cmat c e Minv *ᵥ (A⁻¹ *ᵥ fun j ↦ c j (Minv x)))) -
          lin e (fun j ↦ c j (Minv x)) by abel, ← h3]
    abel
  have hl : ginv (c := c) (e := e) Minv A⁻¹ * (M - frk c e) = 1 := by
    ext y
    change ginv Minv A⁻¹ ((M - frk c e) y) = y
    rw [ginv_apply]
    set γ : Fin k → ℂ := fun j ↦ c j y with hγ
    have hu : Minv ((M - frk c e) y) = y - ∑ i, γ i • Minv (e i) := by
      rw [_root_.sub_apply, map_sub, hM', frk_apply, map_sum]
      simp [γ, map_smul]
    have hw : (fun j ↦ c j (Minv ((M - frk c e) y))) = A *ᵥ γ := by
      rw [hu, ← hAv]
      ext j
      simp [γ, cmat, mulVec, dotProduct, map_sum, map_smul, mul_comm]
    rw [hw, mulVec_mulVec, nonsing_inv_mul _ hAu, one_mulVec, hu]
    abel
  refine ⟨⟨⟨_, _, hr, hl⟩, rfl⟩, ?_⟩
  exact Ring.inverse_unit ⟨_, _, hr, hl⟩

/-- Conversely, invertibility of `M − frk c e` forces `det (1 − C) ≠ 0` when the `e i` are
independent. -/
theorem det_ne_zero_of_isUnit [CompleteSpace X] (he : LinearIndependent ℂ e)
    {M Minv : X →L[ℂ] X}
    (h1 : M * Minv = 1) (hU : IsUnit (M - frk c e)) : (1 - cmat c e Minv).det ≠ 0 := by
  intro hd
  obtain ⟨γ, hγ0, hγ⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hd
  have hinj := (ContinuousLinearMap.isUnit_iff_bijective.mp hU).1
  have hx : (M - frk c e) (∑ i, γ i • Minv (e i)) = 0 := by
    have h3 : γ - cmat c e Minv *ᵥ γ = (1 - cmat c e Minv) *ᵥ γ := by
      rw [sub_mulVec, one_mulVec]
    rw [_root_.sub_apply, apply_sum_smul h1, frk_sum_smul, ← lin_sub, h3, hγ]
    simp [lin]
  have hx0 : ∑ i, γ i • Minv (e i) = 0 := hinj (by rw [hx, map_zero])
  have hl : lin e γ = 0 := by rw [← apply_sum_smul h1, hx0, map_zero]
  exact hγ0 (funext (Fintype.linearIndependent_iff.mp he γ hl))

/-! ### Analyticity of determinants and of the reduced data -/

/-- If `∀ i j, AnalyticAt ℂ (fun z ↦ A z i j) z₀`, then `fun z ↦ (A z).det` is analytic at `z₀`.
-/
theorem analyticAt_det {n : ℕ} {A : ℂ → Matrix (Fin n) (Fin n) ℂ} {z₀ : ℂ}
    (h : ∀ i j, AnalyticAt ℂ (fun z ↦ A z i j) z₀) :
    AnalyticAt ℂ (fun z ↦ (A z).det) z₀ := by
  simp only [Matrix.det_apply]
  refine Finset.analyticAt_fun_sum _ fun σ _ ↦ ?_
  simp only [Units.smul_def, zsmul_eq_mul]
  exact analyticAt_const.mul (Finset.analyticAt_fun_prod _ fun i _ ↦ h _ _)

/-- If `∀ i j, AnalyticAt ℂ (fun z ↦ A z i j) z₀`, then `fun z ↦ (A z).adjugate i j` is analytic
at `z₀`. -/
theorem analyticAt_adjugate {n : ℕ} {A : ℂ → Matrix (Fin n) (Fin n) ℂ} {z₀ : ℂ}
    (h : ∀ i j, AnalyticAt ℂ (fun z ↦ A z i j) z₀) (i j : Fin n) :
    AnalyticAt ℂ (fun z ↦ (A z).adjugate i j) z₀ := by
  simp only [Matrix.adjugate_apply]
  refine analyticAt_det fun i' j' ↦ ?_
  by_cases hij : i' = j
  · subst hij
    simp only [Matrix.updateRow_self]
    exact analyticAt_const
  · simp only [Matrix.updateRow_ne hij]
    exact h _ _

/-- If `Mi` is analytic at `z`, then `fun w ↦ Mi w x` is analytic at `z`. -/
theorem analyticAt_apply_vec {Mi : ℂ → X →L[ℂ] X} {z : ℂ} (h : AnalyticAt ℂ Mi z) (x : X) :
    AnalyticAt ℂ (fun w ↦ Mi w x) z :=
  ((ContinuousLinearMap.apply ℂ X x).analyticAt _).comp h

/-- If `Mi` is analytic at `z`, then `fun w ↦ (1 - cmat c e (Mi w)) i j` is analytic at `z`. -/
theorem analyticAt_entry {Mi : ℂ → X →L[ℂ] X} {z : ℂ} (h : AnalyticAt ℂ Mi z) (i j : Fin k) :
    AnalyticAt ℂ (fun w ↦ (1 - cmat c e (Mi w)) i j) z := by
  simp only [Matrix.sub_apply, cmat, Matrix.of_apply]
  exact analyticAt_const.sub (((c i).analyticAt _).comp (analyticAt_apply_vec h (e j)))

variable (c e) in
/-- The finite-rank part `∑ i, ∑ j, adj i j • (x ↦ c j (Mi x) • Mi (e i))`. -/
def bop (Mi : X →L[ℂ] X) (adj : Matrix (Fin k) (Fin k) ℂ) : X →L[ℂ] X :=
  ∑ i, ∑ j, adj i j • ((c j).smulRight (Mi (e i))).comp Mi

/-- `ginv (c := c) (e := e) Minv Ainv` equals `Minv + bop c e Minv Ainv`. -/
theorem ginv_eq (Minv : X →L[ℂ] X) (Ainv : Matrix (Fin k) (Fin k) ℂ) :
    ginv (c := c) (e := e) Minv Ainv = Minv + bop c e Minv Ainv := rfl

/-- `bop c e Mi` preserves scalar multiplication. -/
theorem bop_smul (Mi : X →L[ℂ] X) (r : ℂ) (adj : Matrix (Fin k) (Fin k) ℂ) :
    bop c e Mi (r • adj) = r • bop c e Mi adj := by
  simp only [bop, Finset.smul_sum, Matrix.smul_apply, smul_eq_mul, mul_smul]

/-- `bop c e Mi adj x` expands as the sum `∑ i, (adj *ᵥ fun j ↦ c j (Mi x)) i • Mi (e i)`. -/
theorem bop_apply (Mi : X →L[ℂ] X) (adj : Matrix (Fin k) (Fin k) ℂ) (x : X) :
    bop c e Mi adj x = ∑ i, (adj *ᵥ fun j ↦ c j (Mi x)) i • Mi (e i) := by
  rw [← sum_double_smul]
  simp [bop]

/-- If `Mi` is analytic at `z` and `∀ i j, AnalyticAt ℂ (fun w ↦ adj w i j) z`, then `fun w ↦
bop c e (Mi w) (adj w)` is analytic at `z`. -/
theorem analyticAt_bop {Mi : ℂ → X →L[ℂ] X} {adj : ℂ → Matrix (Fin k) (Fin k) ℂ} {z : ℂ}
    (h : AnalyticAt ℂ Mi z) (hadj : ∀ i j, AnalyticAt ℂ (fun w ↦ adj w i j) z) :
    AnalyticAt ℂ (fun w ↦ bop c e (Mi w) (adj w)) z := by
  simp only [bop]
  refine Finset.analyticAt_fun_sum _ fun i _ ↦ Finset.analyticAt_fun_sum _ fun j _ ↦ ?_
  refine (hadj i j).smul ?_
  have h1 : AnalyticAt ℂ (fun w ↦ StrongDual.smulRightL ℂ X X (c j) (Mi w (e i))) z :=
    ((StrongDual.smulRightL ℂ X X (c j)).analyticAt _).comp (analyticAt_apply_vec h _)
  have h2 := h1.mul h
  refine h2.congr (Eventually.of_forall fun w ↦ ?_)
  ext x
  simp

/-! ### The Riesz construction at a point -/

section Riesz

variable [CompleteSpace X]

omit [CompleteSpace X] in
/-- `(S ^ (a + b)) x` equals `(S ^ a) ((S ^ b) x)`. -/
theorem pow_add_apply (S : X →L[ℂ] X) (a b : ℕ) (x : X) :
    (S ^ (a + b)) x = (S ^ a) ((S ^ b) x) := by
  rw [pow_add]; rfl

/-- A compact operator `K`: `1 − K` plus a finite-rank operator with independent range vectors
is invertible. -/
theorem exists_frk_isUnit {K : X →L[ℂ] X} (hK : IsCompactOperator K) :
    ∃ (k : ℕ) (c : Fin k → X →L[ℂ] ℂ) (e : Fin k → X), LinearIndependent ℂ e ∧
      IsUnit (1 - K + frk c e) := by
  obtain ⟨m, hm⟩ := RieszSchauder.exists_ascent hK one_ne_zero
  set N := LinearMap.ker (RieszSchauder.powSub K 1 m)
  have : FiniteDimensional ℂ N := RieszSchauder.finiteDimensional_ker_pow hK one_ne_zero m
  obtain ⟨π, hπ⟩ := Submodule.ClosedComplemented.of_finiteDimensional N
  let b := Module.finBasis ℂ N
  let c (i : Fin (Module.finrank ℂ N)) : X →L[ℂ] ℂ :=
    LinearMap.toContinuousLinearMap (b.coord i) ∘L π
  refine ⟨_, c, fun i ↦ (b i : X), b.linearIndependent.map' N.subtype N.ker_subtype, ?_⟩
  set P := frk c fun i ↦ (b i : X)
  have hP (x : X) : P x = π x := by
    have h := congrArg Subtype.val (b.sum_repr (π x))
    rw [Submodule.coe_sum] at h
    exact (frk_apply _ _ x).trans h
  have hPc : IsCompactOperator P := by
    rw [show (P : X → X) = (N.subtypeL ∘L π : X →L[ℂ] X) from funext hP]
    exact ((isCompactOperator_id_iff_finiteDimensional (𝕜 := ℂ)).2 this).comp_clm π |>.clm_comp
      N.subtypeL
  -- by the Fredholm alternative for the compact operator `K - P` it is enough to show injectivity
  have h1 : 1 - K + P = algebraMap ℂ (X →L[ℂ] X) 1 - (K - P) := by rw [map_one]; abel
  refine h1 ▸ ((hK.sub hPc).hasEigenvalue_or_mem_resolventSet one_ne_zero).resolve_left fun h ↦ ?_
  obtain ⟨x, hx, hx0⟩ := h.exists_hasEigenvector
  set S : X →L[ℂ] X := K - (1 : ℂ) • 1
  have hSx : S x = π x := by
    have h : K x - P x = (1 : ℂ) • x := Module.End.mem_eigenspace_iff.1 hx
    rw [hP] at h
    change K x - (1 : ℂ) • x = _
    rw [← h, sub_sub_cancel]
  -- `S x ∈ ker Sᵐ`, so `x ∈ ker Sᵐ⁺¹ = ker Sᵐ` and `S x = π x = x`; hence `x = Sᵐ x = 0`
  have hxN : x ∈ N := by
    rw [← hm (m + 1) m.le_succ, RieszSchauder.rs_mem_ker_powSub, pow_succ]
    exact (congrArg (S ^ m) hSx).trans (RieszSchauder.rs_mem_ker_powSub.1 (π x).property)
  have hfix : S x = x := hSx.trans (congrArg Subtype.val (hπ ⟨x, hxN⟩))
  refine hx0 (Eq.trans ?_ (RieszSchauder.rs_mem_ker_powSub.1 hxN))
  have hj (j : ℕ) : (S ^ j) x = x := by
    induction j with
    | zero => rfl
    | succ j ih => exact (congrArg (S ^ j) hfix).trans ih
  exact (hj m).symm

end Riesz

/-! ### Local reduction near a point -/

section Local

variable [CompleteSpace X]

/-- Local reduction data for `z ↦ 1 − F z` near `z₁`: an analytic scalar `d` whose zeros are the
non-invertible points, and a formula `(1 − F z)⁻¹ = Mi z + (d z)⁻¹ • B z` with `B z` of finite
rank. -/
structure LocalData (F : ℂ → X →L[ℂ] X) (z₁ : ℂ) where
  /-- The determinant. -/
  d : ℂ → ℂ
  /-- The analytic part of the inverse. -/
  Mi : ℂ → X →L[ℂ] X
  /-- The finite-rank numerator. -/
  B : ℂ → X →L[ℂ] X
  /-- The rank bound. -/
  k : ℕ
  /-- The vectors spanning the range of `B z`. -/
  v : Fin k → ℂ → X
  /-- The coefficients of `B z x`. -/
  θ : X → Fin k → ℂ → ℂ
  /-- Near `z₁` all the data are analytic, `d z ≠ 0` exactly when `1 − F z` is invertible, the
  formula for the inverse holds, and the range of `B z` is spanned by the vectors `v i z`. -/
  ev : ∀ᶠ z in 𝓝 z₁, AnalyticAt ℂ d z ∧ AnalyticAt ℂ Mi z ∧ AnalyticAt ℂ B z ∧
    (∀ i, AnalyticAt ℂ (v i) z) ∧ (∀ x i, AnalyticAt ℂ (θ x i) z) ∧
    (IsUnit (1 - F z) ↔ d z ≠ 0) ∧
    (d z ≠ 0 → Ring.inverse (1 - F z) = Mi z + (d z)⁻¹ • B z) ∧
    ∀ x, B z x = ∑ i, θ x i z • v i z

/-- If `F` is analytic at `z₁` and `F z₁` is a compact operator, then `LocalData F z₁` is
nonempty. -/
theorem nonempty_localData {F : ℂ → X →L[ℂ] X} {z₁ : ℂ} (hF : AnalyticAt ℂ F z₁)
    (hK : IsCompactOperator (F z₁)) : Nonempty (LocalData F z₁) := by
  obtain ⟨k, c, e, he, hU⟩ := exists_frk_isUnit hK
  set M : ℂ → X →L[ℂ] X := fun z ↦ 1 - F z + frk c e with hM
  have hMan : AnalyticAt ℂ M z₁ := (analyticAt_const.sub hF).add analyticAt_const
  obtain ⟨u, hu⟩ := hU
  have hMi : AnalyticAt ℂ (fun z ↦ Ring.inverse (M z)) z₁ := by
    have hinv : AnalyticAt ℂ Ring.inverse (M z₁) := by
      have := analyticAt_inverse (𝕜 := ℂ) u
      rwa [hu] at this
    exact AnalyticAt.comp (f := M) hinv hMan
  have hUev : ∀ᶠ z in 𝓝 z₁, IsUnit (M z) :=
    hMan.continuousAt.preimage_mem_nhds (Units.isOpen.mem_nhds ⟨u, hu⟩)
  refine ⟨⟨fun z ↦ (1 - cmat c e (Ring.inverse (M z))).det, fun z ↦ Ring.inverse (M z),
    fun z ↦ bop c e (Ring.inverse (M z)) (1 - cmat c e (Ring.inverse (M z))).adjugate, k,
    fun i z ↦ Ring.inverse (M z) (e i),
    fun x i z ↦ ((1 - cmat c e (Ring.inverse (M z))).adjugate *ᵥ
      fun j ↦ c j (Ring.inverse (M z) x)) i, ?_⟩⟩
  filter_upwards [hMi.eventually_analyticAt, hUev] with z hz hzu
  have hentry : ∀ i j, AnalyticAt ℂ (fun w ↦ (1 - cmat c e (Ring.inverse (M w))) i j) z :=
    analyticAt_entry hz
  have h1 : M z * Ring.inverse (M z) = 1 := Ring.mul_inverse_cancel _ hzu
  have h2 : Ring.inverse (M z) * M z = 1 := Ring.inverse_mul_cancel _ hzu
  have hFz : 1 - F z = M z - frk c e := by simp [hM]
  refine ⟨analyticAt_det hentry, hz, analyticAt_bop hz (analyticAt_adjugate hentry),
    fun i ↦ analyticAt_apply_vec hz _, fun x i ↦ ?_, ?_, ?_, fun x ↦ ?_⟩
  · simp only [mulVec, dotProduct]
    exact Finset.analyticAt_fun_sum _ fun j _ ↦
      (analyticAt_adjugate hentry i j).mul (((c j).analyticAt _).comp (analyticAt_apply_vec hz x))
  · rw [hFz]
    exact ⟨det_ne_zero_of_isUnit he h1, fun hd ↦ (isUnit_and_inverse h1 h2 hd).1⟩
  · intro hd
    rw [hFz, (isUnit_and_inverse h1 h2 hd).2, ginv_eq, Matrix.inv_def, bop_smul,
      Ring.inverse_eq_inv']
  · rw [bop_apply]

/-- If `F` is analytic at `z₁` and `F z₁` is a compact operator, then `(∀ᶠ z in 𝓝 z₁, ¬ IsUnit (1
- F z))` or eventually along `𝓝[≠] z₁` in the variable `z`, `1 - F z` is a unit. -/
theorem local_dichotomy {F : ℂ → X →L[ℂ] X} {z₁ : ℂ} (hF : AnalyticAt ℂ F z₁)
    (hK : IsCompactOperator (F z₁)) :
    (∀ᶠ z in 𝓝 z₁, ¬ IsUnit (1 - F z)) ∨ ∀ᶠ z in 𝓝[≠] z₁, IsUnit (1 - F z) := by
  obtain ⟨D⟩ := nonempty_localData hF hK
  rcases D.ev.self_of_nhds.1.eventually_eq_zero_or_eventually_ne_zero with h | h
  · left
    filter_upwards [h, D.ev] with z hz hev
    exact fun hu ↦ (hev.2.2.2.2.2.1.mp hu) hz
  · right
    filter_upwards [h, nhdsWithin_le_nhds D.ev] with z hz hev
    exact hev.2.2.2.2.2.1.mpr hz

/-- The inverse of the operator family is meromorphic at the indicated point under the local
finite-rank representation. -/
theorem meromorphicAt_inverse {F : ℂ → X →L[ℂ] X} {z₁ : ℂ} (hF : AnalyticAt ℂ F z₁)
    (hK : IsCompactOperator (F z₁)) :
    MeromorphicAt (fun z ↦ Ring.inverse (1 - F z)) z₁ := by
  obtain ⟨D⟩ := nonempty_localData hF hK
  have hev := D.ev.self_of_nhds
  rcases hev.1.eventually_eq_zero_or_eventually_ne_zero with h | h
  · have h' : (fun _ ↦ (0 : X →L[ℂ] X)) =ᶠ[𝓝[≠] z₁] fun z ↦ Ring.inverse (1 - F z) := by
      filter_upwards [nhdsWithin_le_nhds h, nhdsWithin_le_nhds D.ev] with z hz hz'
      rw [Ring.inverse_non_unit _ fun hu ↦ (hz'.2.2.2.2.2.1.mp hu) hz]
    exact analyticAt_const.meromorphicAt.congr h'
  · have hm : MeromorphicAt (fun z ↦ D.Mi z + (D.d z)⁻¹ • D.B z) z₁ :=
      hev.2.1.meromorphicAt.fun_add (hev.1.meromorphicAt.inv.fun_smul hev.2.2.1.meromorphicAt)
    refine hm.congr ?_
    filter_upwards [h, nhdsWithin_le_nhds D.ev] with z hz hz'
    exact (hz'.2.2.2.2.2.2.1 hz).symm

/-- **Global dichotomy** on a connected open set. -/
theorem global_dichotomy {Ω : Set ℂ} {F : ℂ → X →L[ℂ] X} (hΩ : IsOpen Ω)
    (hconn : IsPreconnected Ω) (hF : AnalyticOnNhd ℂ F Ω)
    (hK : ∀ z ∈ Ω, IsCompactOperator (F z)) :
    (∀ z ∈ Ω, ∀ᶠ w in 𝓝 z, ¬ IsUnit (1 - F w)) ∨
      ∀ z ∈ Ω, ∀ᶠ w in 𝓝[≠] z, IsUnit (1 - F w) := by
  set U := {z | z ∈ Ω ∧ ∀ᶠ w in 𝓝 z, ¬ IsUnit (1 - F w)} with hU
  set V := {z | z ∈ Ω ∧ ∀ᶠ w in 𝓝[≠] z, IsUnit (1 - F w)} with hV
  have hUo : IsOpen U := hΩ.inter isOpen_setOfPred_eventually_nhds
  have hVo : IsOpen V := by
    rw [isOpen_iff_mem_nhds]
    rintro z ⟨hzΩ, hz⟩
    filter_upwards [hΩ.mem_nhds hzΩ, eventually_nhdsWithin_iff.mp hz] with w hwΩ hw
    refine ⟨hwΩ, ?_⟩
    by_cases hwz : w = z
    · subst hwz; exact hz
    · have hcont : ContinuousAt (fun y ↦ 1 - F y) w :=
        continuousAt_const.sub (hF w hwΩ).continuousAt
      exact nhdsWithin_le_nhds (hcont.preimage_mem_nhds (Units.isOpen.mem_nhds (hw hwz)))
  have hdisj : Disjoint U V := by
    rw [Set.disjoint_left]
    rintro z ⟨_, hzU⟩ ⟨_, hzV⟩
    obtain ⟨w, hw1, hw2⟩ := ((hzU.filter_mono nhdsWithin_le_nhds).and hzV).exists
    exact hw1 hw2
  have hcover : Ω ⊆ U ∪ V := fun z hz ↦
    (local_dichotomy (hF z hz) (hK z hz)).elim (fun h ↦ Or.inl ⟨hz, h⟩)
      (fun h ↦ Or.inr ⟨hz, h⟩)
  rcases hconn.subset_or_subset hUo hVo hdisj hcover with h | h
  · exact Or.inl fun z hz ↦ (h hz).2
  · exact Or.inr fun z hz ↦ (h hz).2

end Local

/-! ### Circle integrals -/

section Circle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℂ F'] [CompleteSpace F']

/-- `(∮ z in C(c, R), L (f z))` equals `L (∮ z in C(c, R), f z)`. -/
theorem circleIntegral_clm (L : E →L[ℂ] F') {f : ℂ → E} {c : ℂ} {R : ℝ}
    (hf : CircleIntegrable f c R) : (∮ z in C(c, R), L (f z)) = L (∮ z in C(c, R), f z) := by
  simp only [circleIntegral]
  rw [← L.intervalIntegral_comp_comm hf.out]
  simp [map_smul]

omit [CompleteSpace E] in
/-- Cauchy's theorem: the circle integral of a holomorphic function vanishes. -/
theorem circleIntegral_eq_zero_of_diffOn {f : ℂ → E} {z₀ : ℂ} {ε δ : ℝ} (hε : 0 ≤ ε)
    (hεδ : ε < δ) (hf : DifferentiableOn ℂ f (Metric.ball z₀ δ)) :
    (∮ z in C(z₀, ε), f z) = 0 :=
  Complex.circleIntegral_eq_zero_of_differentiable_on_off_countable hε Set.countable_empty
    (hf.continuousOn.mono (Metric.closedBall_subset_ball hεδ))
    fun _ hz ↦ hf.differentiableAt
      (Metric.isOpen_ball.mem_nhds (Metric.ball_subset_ball hεδ.le hz.1))

/-- Iterated `dslope` at `z₀`. -/
def itds (z₀ : ℂ) (v : ℂ → E) : ℕ → ℂ → E
  | 0 => v
  | n + 1 => dslope (itds z₀ v n) z₀

/-- The iterated difference quotients of a holomorphic function are holomorphic. -/
theorem itds_differentiableOn {z₀ : ℂ} {δ : ℝ} {v : ℂ → E} (hδ : 0 < δ)
    (hv : DifferentiableOn ℂ v (Metric.ball z₀ δ)) (n : ℕ) :
    DifferentiableOn ℂ (itds z₀ v n) (Metric.ball z₀ δ) := by
  induction n with
  | zero => exact hv
  | succ n ih => exact (Complex.differentiableOn_dslope (Metric.ball_mem_nhds z₀ hδ)).2 ih

omit [CompleteSpace E] in
/-- Taylor expansion with an iterated-`dslope` remainder. -/
theorem taylor_itds (z₀ : ℂ) (v : ℂ → E) (P : ℕ) (z : ℂ) :
    v z = ∑ a : Fin P, (z - z₀) ^ (a : ℕ) • itds z₀ v a z₀ + (z - z₀) ^ P • itds z₀ v P z := by
  induction P with
  | zero => simp [itds]
  | succ P ih =>
    have hstep : itds z₀ v P z = itds z₀ v P z₀ + (z - z₀) • itds z₀ v (P + 1) z := by
      rw [show itds z₀ v (P + 1) = dslope (itds z₀ v P) z₀ from rfl, sub_smul_dslope]
      abel
    rw [Fin.sum_univ_castSucc]
    conv_lhs => rw [ih, hstep]
    simp only [Fin.val_castSucc, Fin.val_last, smul_add, smul_smul, ← pow_succ]
    abel

/-- The circle integral of `(z − z₀)^{−P} ψ(z) v(z)` lies in the span of the first `P` Taylor
coefficients of `v` at `z₀`. -/
theorem circleIntegral_mem_span {z₀ : ℂ} {ε δ : ℝ} (hε : 0 < ε) (hεδ : ε < δ) {ψ : ℂ → ℂ}
    {v : ℂ → E} (hψ : DifferentiableOn ℂ ψ (Metric.ball z₀ δ))
    (hv : DifferentiableOn ℂ v (Metric.ball z₀ δ)) (P : ℕ) :
    (∮ z in C(z₀, ε), ((z - z₀) ^ P)⁻¹ • ψ z • v z) ∈
      Submodule.span ℂ (Set.range fun a : Fin P ↦ itds z₀ v a z₀) := by
  have hδ : 0 < δ := hε.trans hεδ
  have hsub : Metric.sphere z₀ ε ⊆ Metric.ball z₀ δ := fun z hz ↦ by
    rw [Metric.mem_sphere] at hz; rw [Metric.mem_ball]; linarith
  have hne : ∀ z ∈ Metric.sphere z₀ ε, (z - z₀) ^ P ≠ 0 := fun z hz ↦
    pow_ne_zero _ (sub_ne_zero.mpr fun h ↦ by
      rw [Metric.mem_sphere, h, dist_self] at hz; exact hε.ne' hz.symm)
  set L : (Fin P → ℂ) →L[ℂ] E := ∑ a : Fin P,
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin P ↦ ℂ) a).smulRight
      (itds z₀ v (a : ℕ) z₀) with hL
  set g : ℂ → Fin P → ℂ := fun z a ↦ ((z - z₀) ^ P)⁻¹ * ψ z * (z - z₀) ^ (a : ℕ) with hg
  have hLg : ∀ z, L (g z) = ∑ a : Fin P, g z a • itds z₀ v a z₀ := fun z ↦ by simp [hL]
  have heq : Set.EqOn (fun z ↦ ((z - z₀) ^ P)⁻¹ • ψ z • v z)
      (fun z ↦ L (g z) + ψ z • itds z₀ v P z) (Metric.sphere z₀ ε) := by
    intro z hz
    change ((z - z₀) ^ P)⁻¹ • ψ z • v z = L (g z) + ψ z • itds z₀ v P z
    rw [hLg, taylor_itds z₀ v P z]
    simp only [smul_add, Finset.smul_sum, smul_smul, hg]
    congr 1
    · exact Finset.sum_congr rfl fun a _ ↦ by rw [mul_assoc]
    · rw [mul_left_comm, inv_mul_cancel₀ (hne z hz), mul_one]
  have hψc : ContinuousOn ψ (Metric.sphere z₀ ε) := hψ.continuousOn.mono hsub
  have hgc : ContinuousOn g (Metric.sphere z₀ ε) := by
    refine continuousOn_pi.mpr fun a ↦ ?_
    fun_prop
  have hI1 : CircleIntegrable g z₀ ε := hgc.circleIntegrable hε.le
  have hI2 : CircleIntegrable (fun z ↦ L (g z)) z₀ ε :=
    (L.continuous.comp_continuousOn hgc).circleIntegrable hε.le
  have hI3 : CircleIntegrable (fun z ↦ ψ z • itds z₀ v P z) z₀ ε :=
    (hψc.smul ((itds_differentiableOn hδ hv P).continuousOn.mono hsub)).circleIntegrable hε.le
  rw [circleIntegral.integral_congr hε.le heq, circleIntegral.integral_add hI2 hI3,
    circleIntegral_eq_zero_of_diffOn (f := fun z ↦ ψ z • itds z₀ v P z) hε.le hεδ
      (hψ.smul (itds_differentiableOn hδ hv P)),
    add_zero, circleIntegral_clm L hI1, hL]
  simp only [FunLike.coe_sum, Finset.sum_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply]
  exact Submodule.sum_mem _ fun a _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)

end Circle

end AnalyticFredholmAux

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
  {Ω : Set ℂ} {F : ℂ → X →L[ℂ] X}

/-- **Analytic Fredholm theorem.** -/
theorem forall_not_isUnit_one_sub_or_meromorphicOn_inverse (hΩ : IsOpen Ω)
    (hconn : IsPreconnected Ω) (hF : AnalyticOnNhd ℂ F Ω)
    (hK : ∀ z ∈ Ω, IsCompactOperator (F z)) :
    (∀ z ∈ Ω, ¬ IsUnit (1 - F z)) ∨
      ((∀ K : Set ℂ, IsCompact K → K ⊆ Ω → {z ∈ K | ¬ IsUnit (1 - F z)}.Finite) ∧
        MeromorphicOn (fun z ↦ Ring.inverse (1 - F z)) Ω) := by
  rcases AnalyticFredholmAux.global_dichotomy hΩ hconn hF hK with h | h
  · exact Or.inl fun z hz ↦ (h z hz).self_of_nhds
  refine Or.inr ⟨fun K hKc hKΩ ↦ ?_, fun z hz ↦
    AnalyticFredholmAux.meromorphicAt_inverse (hF z hz) (hK z hz)⟩
  obtain ⟨t, -, hcover⟩ := hKc.elim_nhds_subcover (fun z ↦ {w | w ≠ z → IsUnit (1 - F w)})
    fun z hz ↦ eventually_nhdsWithin_iff.mp (h z (hKΩ hz))
  refine t.finite_toSet.subset fun w hw ↦ ?_
  obtain ⟨hwK, hwnu⟩ := hw
  have hw' := hcover hwK
  simp only [Set.mem_iUnion] at hw'
  obtain ⟨z, hzt, hwz⟩ := hw'
  by_contra hwt
  exact hwnu (hwz fun hwz' ↦ hwt (hwz' ▸ hzt))

/-- The circle integral of `M + ∑ᵢ (z - z₀)⁻ᴾ ψᵢ vᵢ`, with `M`, `ψᵢ` and `vᵢ` holomorphic in a
larger disc, lies in the span of the iterated difference quotients of the `vᵢ` at `z₀`. -/
private theorem circleIntegral_add_sum_mem_span {ι : Type*} [Fintype ι] {z₀ : ℂ} {ε δ : ℝ}
    (hε0 : 0 < ε) (hεδ : ε < δ) (P : ℕ) {R M : ℂ → X} {ψ : ι → ℂ → ℂ} {v : ι → ℂ → X}
    (hM : DifferentiableOn ℂ M (Metric.ball z₀ δ))
    (hψ : ∀ i, DifferentiableOn ℂ (ψ i) (Metric.ball z₀ δ))
    (hv : ∀ i, DifferentiableOn ℂ (v i) (Metric.ball z₀ δ))
    (hR : Set.EqOn R (fun z ↦ M z + ∑ i, ((z - z₀) ^ P)⁻¹ • ψ i z • v i z)
      (Metric.sphere z₀ ε)) :
    (∮ z in C(z₀, ε), R z) ∈ Submodule.span ℂ (Set.range fun p : ι × Fin P ↦
      AnalyticFredholmAux.itds z₀ (v p.1) (p.2 : ℕ) z₀) := by
  have hsub : Metric.sphere z₀ ε ⊆ Metric.ball z₀ δ :=
    Metric.sphere_subset_closedBall.trans (Metric.closedBall_subset_ball hεδ)
  have hterm (i : ι) : ContinuousOn (fun z ↦ ((z - z₀) ^ P)⁻¹ • ψ i z • v i z)
      (Metric.sphere z₀ ε) :=
    (((continuousOn_id.sub continuousOn_const).pow P).inv₀ fun z hz ↦
      pow_ne_zero _ (sub_ne_zero.2 (Metric.ne_of_mem_sphere hz hε0.ne'))).smul
        (((hψ i).continuousOn.mono hsub).smul ((hv i).continuousOn.mono hsub))
  rw [circleIntegral.integral_congr hε0.le hR,
    circleIntegral.integral_add ((hM.continuousOn.mono hsub).circleIntegrable hε0.le)
      ((continuousOn_finsetSum _ fun i _ ↦ hterm i).circleIntegrable hε0.le),
    AnalyticFredholmAux.circleIntegral_eq_zero_of_diffOn hε0.le hεδ hM, zero_add,
    circleIntegral.integral_fun_sum fun i _ ↦ (hterm i).circleIntegrable hε0.le]
  refine Submodule.sum_mem _ fun i _ ↦ Submodule.span_mono ?_
    (AnalyticFredholmAux.circleIntegral_mem_span hε0 hεδ (hψ i) (hv i) P)
  rintro _ ⟨a, rfl⟩
  exact ⟨(i, a), rfl⟩

/-- In the regular case, the residues of `(1 − F)⁻¹` have finite rank: small circle integrals of
the inverse around any point of `Ω` have finite-dimensional range. -/
theorem finiteDimensional_range_circleIntegral_inverse (hΩ : IsOpen Ω)
    (hconn : IsPreconnected Ω) (hF : AnalyticOnNhd ℂ F Ω)
    (hK : ∀ z ∈ Ω, IsCompactOperator (F z)) (hreg : ∃ z ∈ Ω, IsUnit (1 - F z)) {z₀ : ℂ}
    (hz₀ : z₀ ∈ Ω) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), FiniteDimensional ℂ (LinearMap.range
      ((circleIntegral (fun z ↦ Ring.inverse (1 - F z)) z₀ ε : X →L[ℂ] X) : X →ₗ[ℂ] X)) := by
  have hV : ∀ z ∈ Ω, ∀ᶠ w in 𝓝[≠] z, IsUnit (1 - F w) := by
    rcases AnalyticFredholmAux.global_dichotomy hΩ hconn hF hK with h | h
    · obtain ⟨z, hz, hu⟩ := hreg
      exact absurd hu (h z hz).self_of_nhds
    · exact h
  obtain ⟨D⟩ := AnalyticFredholmAux.nonempty_localData (hF z₀ hz₀) (hK z₀ hz₀)
  have hnz : ¬ ∀ᶠ z in 𝓝 z₀, D.d z = 0 := by
    intro h
    obtain ⟨w, ⟨hw0, hwev⟩, hwu⟩ :=
      (((h.and D.ev).filter_mono nhdsWithin_le_nhds).and (hV z₀ hz₀)).exists
    exact (hwev.2.2.2.2.2.1.mp hwu) hw0
  obtain ⟨P, g, hg, hg0, hdeq⟩ :=
    D.ev.self_of_nhds.1.exists_eventuallyEq_pow_smul_ne_zero_iff.mpr hnz
  have hgne : ∀ᶠ z in 𝓝 z₀, g z ≠ 0 := hg.continuousAt.eventually_ne hg0
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.mp
    ((D.ev.and hdeq).and (hgne.and hg.eventually_analyticAt))
  filter_upwards [Ioo_mem_nhdsGT hδ] with ε hε
  obtain ⟨hε0, hεδ⟩ := hε
  set W := Submodule.span ℂ
    (Set.range fun p : Fin D.k × Fin P ↦
      AnalyticFredholmAux.itds z₀ (D.v p.1) (p.2 : ℕ) z₀) with hW
  have : FiniteDimensional ℂ W := FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
  refine Submodule.finiteDimensional_of_le (S₂ := W) ?_
  rintro _ ⟨x, rfl⟩
  have hsub : Metric.sphere z₀ ε ⊆ Metric.ball z₀ δ := 
    Metric.sphere_subset_closedBall.trans (Metric.closedBall_subset_ball hεδ)
  have hne0 : ∀ z ∈ Metric.sphere z₀ ε, z - z₀ ≠ 0 := fun z hz ↦
    sub_ne_zero.2 (Metric.ne_of_mem_sphere hz hε0.ne')
  have hdne : ∀ z ∈ Metric.sphere z₀ ε, D.d z ≠ 0 := fun z hz ↦ by
    rw [(hball z (hsub hz)).1.2, smul_eq_mul]
    exact mul_ne_zero (pow_ne_zero _ (hne0 z hz)) (hball z (hsub hz)).2.1
  have hdiffMi : DifferentiableOn ℂ (fun z ↦ D.Mi z x) (Metric.ball z₀ δ) := fun z hz ↦
    (AnalyticFredholmAux.analyticAt_apply_vec (hball z hz).1.1.2.1 x).differentiableAt
      |>.differentiableWithinAt
  have hdiffv : ∀ i, DifferentiableOn ℂ (D.v i) (Metric.ball z₀ δ) := fun i z hz ↦
    ((hball z hz).1.1.2.2.2.1 i).differentiableAt.differentiableWithinAt
  have hdiffψ : ∀ i, DifferentiableOn ℂ (fun z ↦ (g z)⁻¹ * D.θ x i z) (Metric.ball z₀ δ) :=
    fun i z hz ↦ (((hball z hz).2.2.inv (hball z hz).2.1).mul
      ((hball z hz).1.1.2.2.2.2.1 x i)).differentiableAt.differentiableWithinAt
  have hcont : ContinuousOn (fun z ↦ D.Mi z + (D.d z)⁻¹ • D.B z) (Metric.sphere z₀ ε) := by
    refine ContinuousOn.add ?_ (ContinuousOn.smul (ContinuousOn.inv₀ ?_ hdne) ?_) <;>
      intro z hz
    · exact (hball z (hsub hz)).1.1.2.1.continuousAt.continuousWithinAt
    · exact (hball z (hsub hz)).1.1.1.continuousAt.continuousWithinAt
    · exact (hball z (hsub hz)).1.1.2.2.1.continuousAt.continuousWithinAt
  have hform : Set.EqOn (fun z ↦ Ring.inverse (1 - F z))
      (fun z ↦ D.Mi z + (D.d z)⁻¹ • D.B z) (Metric.sphere z₀ ε) := fun z hz ↦
    (hball z (hsub hz)).1.1.2.2.2.2.2.2.1 (hdne z hz)
  have hInt : CircleIntegrable (fun z ↦ Ring.inverse (1 - F z)) z₀ ε :=
    (hcont.congr hform).circleIntegrable hε0.le
  have hpt : Set.EqOn (fun z ↦ (ContinuousLinearMap.apply ℂ X x) (Ring.inverse (1 - F z)))
      (fun z ↦ D.Mi z x + ∑ i, ((z - z₀) ^ P)⁻¹ • ((g z)⁻¹ * D.θ x i z) • D.v i z)
      (Metric.sphere z₀ ε) := by
    intro z hz
    have hb := hball z (hsub hz)
    simp only [ContinuousLinearMap.apply_apply]
    rw [hb.1.1.2.2.2.2.2.2.1 (hdne z hz)]
    simp only [_root_.add_apply, _root_.smul_apply]
    rw [hb.1.1.2.2.2.2.2.2.2 x, Finset.smul_sum, hb.1.2, smul_eq_mul, mul_inv]
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦ by simp only [smul_smul, mul_assoc]
  change (∮ z in C(z₀, ε), Ring.inverse (1 - F z)) x ∈ W
  rw [← ContinuousLinearMap.apply_apply x, ← AnalyticFredholmAux.circleIntegral_clm _ hInt]
  exact circleIntegral_add_sum_mem_span hε0 hεδ P hdiffMi hdiffψ hdiffv hpt

end Spectral
