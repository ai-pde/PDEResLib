import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Basic.Real.Pointwise

/-!
# Pucci extremal operators

For ellipticity constants `0 < λ ≤ Λ`, the **Pucci extremal operators** on symmetric `d × d` matrices
are

  `𝓜⁺(M) = sup_{A ∈ 𝒜} tr(A M)`,   `𝓜⁻(M) = inf_{A ∈ 𝒜} tr(A M)`,

where `𝒜 = 𝒜_{λ,Λ}` is the set of symmetric matrices with `λ I ≤ A ≤ Λ I` (`ellipticSet`); equivalently
`𝓜⁺(M) = Λ Σ_{eᵢ > 0} eᵢ + λ Σ_{eᵢ < 0} eᵢ` in terms of the eigenvalues of `M`. Every uniformly
elliptic linear or fully nonlinear operator lies between them, which is why the Krylov–Safonov theory
is stated for the classes defined by `𝓜⁻` and `𝓜⁺` (Caffarelli–Cabré, Chapter 2).

* `pucciMinus_eq_neg_pucciPlus` — `𝓜⁻(M) = −𝓜⁺(−M)`;
* `pucciPlus_add_le`, `pucciMinus_add_le`, … — the chain
  `𝓜⁻(M) + 𝓜⁻(N) ≤ 𝓜⁻(M + N) ≤ 𝓜⁻(M) + 𝓜⁺(N) ≤ 𝓜⁺(M + N) ≤ 𝓜⁺(M) + 𝓜⁺(N)`;
* `pucciPlus_smul`, `pucciMinus_smul` — positive homogeneity;
* `pucciPlus_mono` — ellipticity (monotone in `M`);
* `pucciMinus_le_trace_mul`, `trace_mul_le_pucciPlus` — `𝓜⁻(M) ≤ tr(A M) ≤ 𝓜⁺(M)` for `A ∈ 𝒜`;
* `pucciPlus_le_of_posSemidef` — bounds `𝓜⁺(M) ≤ Λ tr M` for `M ≥ 0`, and `𝓜⁻(M) ≥ λ tr M`.
-/

open Matrix
open scoped Pointwise

noncomputable section

namespace EllipticRegularity

variable {d : ℕ}

/-- The set `𝒜_{λ,Λ}` of symmetric matrices with `λ I ≤ A ≤ Λ I`. -/
def ellipticSet (d : ℕ) (lam Lam : ℝ) : Set (Matrix (Fin d) (Fin d) ℝ) :=
  {A | A.IsSymm ∧ (A - lam • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef ∧
    (Lam • (1 : Matrix (Fin d) (Fin d) ℝ) - A).PosSemidef}

/-- The Pucci maximal operator `𝓜⁺(M) = sup_{A ∈ 𝒜} tr(A M)`. -/
def pucciPlus (lam Lam : ℝ) (M : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  sSup ((fun A => (A * M).trace) '' ellipticSet d lam Lam)

/-- The Pucci minimal operator `𝓜⁻(M) = inf_{A ∈ 𝒜} tr(A M)`. -/
def pucciMinus (lam Lam : ℝ) (M : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  sInf ((fun A => (A * M).trace) '' ellipticSet d lam Lam)

variable {lam Lam : ℝ} {M N : Matrix (Fin d) (Fin d) ℝ}

/-- For positive semidefinite real matrices `A`, `B`: `tr(A B) ≥ 0`. -/
theorem trace_mul_nonneg_of_posSemidef {A B : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosSemidef)
    (hB : B.PosSemidef) : 0 ≤ (A * B).trace := by
  obtain ⟨m, v, rfl⟩ := posSemidef_iff_eq_sum_vecMulVec.mp hB
  rw [Matrix.mul_sum, trace_sum]
  refine Finset.sum_nonneg fun i _ => ?_
  rw [mul_vecMulVec, trace_vecMulVec, dotProduct_comm]
  exact hA.dotProduct_mulVec_nonneg (v i)

/-- `λ I ∈ 𝒜_{λ,Λ}` when `λ ≤ Λ`. -/
theorem smul_one_mem_ellipticSet (hlL : lam ≤ Lam) :
    lam • (1 : Matrix (Fin d) (Fin d) ℝ) ∈ ellipticSet d lam Lam := by
  refine ⟨(isSymm_one).smul lam, by simpa using PosSemidef.zero, ?_⟩
  rw [← sub_smul]
  exact PosSemidef.one.smul (sub_nonneg.mpr hlL)

/-- Every `A ∈ 𝒜_{λ,Λ}` with `λ ≥ 0` is positive semidefinite. -/
theorem ellipticSet.posSemidef (hl : 0 ≤ lam) {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A ∈ ellipticSet d lam Lam) : A.PosSemidef := by
  simpa using hA.2.1.add (PosSemidef.one.smul hl)

/-- For `A ∈ 𝒜_{λ,Λ}` and `P ≥ 0`: `tr(A P) ≤ Λ tr P`. -/
theorem trace_mul_le_of_posSemidef {A P : Matrix (Fin d) (Fin d) ℝ}
    (hA : A ∈ ellipticSet d lam Lam) (hP : P.PosSemidef) : (A * P).trace ≤ Lam * P.trace := by
  have := trace_mul_nonneg_of_posSemidef hA.2.2 hP
  rwa [sub_mul, trace_sub, smul_mul_assoc, one_mul, trace_smul, smul_eq_mul, sub_nonneg] at this

/-- For `A ∈ 𝒜_{λ,Λ}`, `λ ≥ 0`: `tr(A M) ≤ Λ tr(I + M Mᵀ) / 2` (from `tr(A (I − M)(I − M)ᵀ) ≥ 0`). -/
theorem trace_mul_le_bound (hl : 0 ≤ lam) {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A ∈ ellipticSet d lam Lam) (M : Matrix (Fin d) (Fin d) ℝ) :
    (A * M).trace ≤ Lam * (1 + M * Mᵀ).trace / 2 := by
  have hX := trace_mul_nonneg_of_posSemidef (ellipticSet.posSemidef hl hA)
    (posSemidef_self_mul_conjTranspose (1 - M))
  have hT : (A * Mᵀ).trace = (A * M).trace := by
    rw [← trace_transpose, transpose_mul, transpose_transpose, hA.1.eq, trace_mul_comm]
  have hB := trace_mul_le_of_posSemidef hA
    (PosSemidef.one.add (posSemidef_self_mul_conjTranspose M))
  simp only [conjTranspose_eq_transpose_of_trivial, transpose_sub, transpose_one, sub_mul,
    mul_sub, one_mul, mul_one, trace_sub, hT] at hX
  simp only [conjTranspose_eq_transpose_of_trivial, mul_add, mul_one, trace_add] at hB
  rw [trace_add]
  linarith

/-- The set `{tr(A M) : A ∈ 𝒜}` is nonempty. -/
theorem pucci_image_nonempty (hlL : lam ≤ Lam) (M : Matrix (Fin d) (Fin d) ℝ) :
    ((fun A => (A * M).trace) '' ellipticSet d lam Lam).Nonempty :=
  ⟨_, _, smul_one_mem_ellipticSet hlL, rfl⟩

/-- The set `{tr(A M) : A ∈ 𝒜}` is bounded above (for `λ ≥ 0`). -/
theorem pucci_image_bddAbove (hl : 0 ≤ lam) (M : Matrix (Fin d) (Fin d) ℝ) :
    BddAbove ((fun A => (A * M).trace) '' ellipticSet d lam Lam) := by
  refine ⟨Lam * (1 + M * Mᵀ).trace / 2, ?_⟩
  rintro _ ⟨A, hA, rfl⟩
  exact trace_mul_le_bound hl hA M

/-- `{tr(A M) : A ∈ 𝒜} = −{tr(A (−M)) : A ∈ 𝒜}`. -/
theorem pucci_image_neg (M : Matrix (Fin d) (Fin d) ℝ) :
    (fun A => (A * M).trace) '' ellipticSet d lam Lam =
      -((fun A => (A * -M).trace) '' ellipticSet d lam Lam) := by
  ext x
  simp [trace_neg, neg_eq_iff_eq_neg]

/-- Negating the matrix exchanges the upper and lower Pucci operators, up to sign. -/
theorem pucciMinus_eq_neg_pucciPlus :
    pucciMinus lam Lam M = -pucciPlus lam Lam (-M) := by
  rw [pucciMinus, pucci_image_neg, Real.sInf_neg, pucciPlus]

/-- The upper Pucci operator bounds the trace pairing with every admissible elliptic matrix from
above. -/
theorem trace_mul_le_pucciPlus (hl : 0 < lam) {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A ∈ ellipticSet d lam Lam) : (A * M).trace ≤ pucciPlus lam Lam M :=
  le_csSup (pucci_image_bddAbove hl.le M) ⟨A, hA, rfl⟩

/-- The lower Pucci operator bounds the trace pairing with every admissible elliptic matrix from
below. -/
theorem pucciMinus_le_trace_mul (hl : 0 < lam) {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A ∈ ellipticSet d lam Lam) : pucciMinus lam Lam M ≤ (A * M).trace := by
  rw [pucciMinus_eq_neg_pucciPlus, neg_le, ← trace_neg, ← Matrix.mul_neg]
  exact trace_mul_le_pucciPlus hl hA

/-- The upper Pucci operator is subadditive. -/
theorem pucciPlus_add_le (hl : 0 < lam) (hlL : lam ≤ Lam) :
    pucciPlus lam Lam (M + N) ≤ pucciPlus lam Lam M + pucciPlus lam Lam N := by
  refine csSup_le (pucci_image_nonempty hlL _) ?_
  rintro _ ⟨A, hA, rfl⟩
  dsimp only
  rw [Matrix.mul_add, trace_add]
  exact add_le_add (trace_mul_le_pucciPlus hl hA) (trace_mul_le_pucciPlus hl hA)

/-- Adding `N` increases the lower Pucci operator by at most the upper Pucci operator of `N`. -/
theorem pucciMinus_add_le (hl : 0 < lam) (hlL : lam ≤ Lam) :
    pucciMinus lam Lam (M + N) ≤ pucciMinus lam Lam M + pucciPlus lam Lam N := by
  rw [← sub_le_iff_le_add]
  refine le_csInf (pucci_image_nonempty hlL _) ?_
  rintro _ ⟨A, hA, rfl⟩
  have h1 := pucciMinus_le_trace_mul (M := M + N) hl hA
  have h2 := trace_mul_le_pucciPlus (M := N) hl hA
  rw [Matrix.mul_add, trace_add] at h1
  linarith

/-- The lower Pucci operator is superadditive. -/
theorem pucciMinus_add_pucciMinus_le (hl : 0 < lam) (hlL : lam ≤ Lam) :
    pucciMinus lam Lam M + pucciMinus lam Lam N ≤ pucciMinus lam Lam (M + N) := by
  refine le_csInf (pucci_image_nonempty hlL _) ?_
  rintro _ ⟨A, hA, rfl⟩
  dsimp only
  rw [Matrix.mul_add, trace_add]
  exact add_le_add (pucciMinus_le_trace_mul hl hA) (pucciMinus_le_trace_mul hl hA)

/-- Adding `M` increases the upper Pucci operator by at least the lower Pucci operator of `M`. -/
theorem pucciMinus_add_pucciPlus_le (hl : 0 < lam) (hlL : lam ≤ Lam) :
    pucciMinus lam Lam M + pucciPlus lam Lam N ≤ pucciPlus lam Lam (M + N) := by
  rw [← le_sub_iff_add_le']
  refine csSup_le (pucci_image_nonempty hlL _) ?_
  rintro _ ⟨A, hA, rfl⟩
  have h1 := pucciMinus_le_trace_mul (M := M) hl hA
  have h2 := trace_mul_le_pucciPlus (M := M + N) hl hA
  rw [Matrix.mul_add, trace_add] at h2
  linarith

/-- The upper Pucci operator is positively homogeneous. -/
theorem pucciPlus_smul {t : ℝ} (ht : 0 ≤ t) :
    pucciPlus lam Lam (t • M) = t * pucciPlus lam Lam M := by
  open Pointwise in
  have : (fun A => (A * (t • M)).trace) '' ellipticSet d lam Lam =
      t • (fun A => (A * M).trace) '' ellipticSet d lam Lam := by
    rw [← Set.image_smul, Set.image_image]
    simp [trace_smul]
  rw [pucciPlus, this, Real.sSup_smul_of_nonneg ht, smul_eq_mul, pucciPlus]

/-- Positive homogeneity of `𝓜⁻`. -/
theorem pucciMinus_smul {t : ℝ} (ht : 0 ≤ t) :
    pucciMinus lam Lam (t • M) = t * pucciMinus lam Lam M := by
  rw [pucciMinus_eq_neg_pucciPlus, pucciMinus_eq_neg_pucciPlus, ← smul_neg, pucciPlus_smul ht]
  ring

/-- **Ellipticity**: `𝓜⁺` is monotone in the order of symmetric matrices. -/
theorem pucciPlus_mono (hl : 0 < lam) (hlL : lam ≤ Lam) (hN : N.PosSemidef) :
    pucciPlus lam Lam M ≤ pucciPlus lam Lam (M + N) := by
  refine csSup_le (pucci_image_nonempty hlL _) ?_
  rintro _ ⟨A, hA, rfl⟩
  have h1 := trace_mul_nonneg_of_posSemidef (ellipticSet.posSemidef hl.le hA) hN
  have h2 := trace_mul_le_pucciPlus (M := M + N) hl hA
  rw [Matrix.mul_add, trace_add] at h2
  linarith

/-- On a positive semidefinite matrix the Pucci operators are bounded by the trace scaled by the
corresponding ellipticity constants. -/
theorem pucciPlus_le_of_posSemidef (hlL : lam ≤ Lam) (hM : M.PosSemidef) :
    pucciPlus lam Lam M ≤ Lam * M.trace ∧ lam * M.trace ≤ pucciMinus lam Lam M := by
  refine ⟨csSup_le (pucci_image_nonempty hlL _) ?_, le_csInf (pucci_image_nonempty hlL _) ?_⟩
  · rintro _ ⟨A, hA, rfl⟩
    exact trace_mul_le_of_posSemidef hA hM
  · rintro _ ⟨A, hA, rfl⟩
    have := trace_mul_nonneg_of_posSemidef hA.2.1 hM
    rwa [sub_mul, trace_sub, smul_mul_assoc, one_mul, trace_smul, smul_eq_mul, sub_nonneg] at this

end EllipticRegularity
