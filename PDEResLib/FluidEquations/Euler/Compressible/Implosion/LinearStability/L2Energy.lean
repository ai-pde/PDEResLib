import PDEResLib.FluidEquations.Euler.Compressible.Implosion.LinearStability.Space
import PDEResLib.HyperbolicEquations.SymmetricSystems.Linear.L2.EnergyIdentity
import PDEResLib.HyperbolicEquations.SymmetricSystems.Linear.WeightedL2.Generation
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Bessel.Bracket

/-!
# The weighted `L²` energy identity for `L_{E,s}` (BCGJVY (4.11), (4.13), (4.16))

For a background with smooth coefficients (`CoeffSmooth`), the operator `opE bg s` is turned into
the K5 symmetric system `SD` by the symmetrizer `D = diag(1, 1, 1, 1, 3/2)` (`SD_op`:
`SD.op W = D (opE W)`; the `Aₖ` commute with `D`), and conjugated by `√w`, `w = ⟨X⟩^η`
(`WeightedL2.wSys`). K5's energy identity (`re_integral_inner_op_self`) then gives

  `Re ⟨opE W, W⟩_{X^0_η} = ∫ ⟨X⟩^η Re⟨(½ div A − B̃) W, W⟩`   (`re_l2Inner_opE_eq`),

which is the integration by parts of the transport and cross terms in (4.11). The density is
bounded pointwise (`re_inner_N_le`):

  `Re⟨(½ div A − B̃)v, v⟩ ≤ (3c̄_v + ½c̄_x(η + 3) + errFun(X)) |v|²_w`,

where `errFun` collects `∇·Ū`, `η⟨X⟩^{−2}`, `X·Ū/⟨X⟩²`, `∇C̄_s`, `C̄_s X/⟨X⟩²` and the zero-order
terms of (3.9c) other than `3c̄_v` ((4.11a) + (4.13) at `k = 0`). Integrating:
`re_l2Inner_opE_le`.
-/

open PDEResLib (bracket bracket_pos bracket_sq contDiff_bracket continuous_bracket_rpow
  fderiv_bracket_rpow norm_le_bracket one_le_bracket)
open Real Set MeasureTheory
open scoped ContDiff ComplexConjugate InnerProductSpace

noncomputable section

namespace FluidEquations.CompressibleEuler.Implosion
namespace LinearStability
open HyperbolicEquations (pd)

/-- `diag(w_U, w_P, w_B)`. -/
def Dm : St5 →L[ℂ] St5 := matOf fun i j => if i = j then wt i else 0

/-- `e_k ⊗ e_P + e_P ⊗ e_k`. -/
def Sm (k : Fin 3) : St5 →L[ℂ] St5 :=
  matOf fun i j => if (i = uIdx k ∧ j = 3) ∨ (i = 3 ∧ j = uIdx k) then 1 else 0

/-- `uIdx k` differs from `3`. -/
theorem uIdx_ne_three (k : Fin 3) : uIdx k ≠ 3 := by
  intro h; have := congrArg Fin.val h; simp [uIdx] at this; omega

/-- `uIdx k` differs from `4`. -/
theorem uIdx_ne_four (k : Fin 3) : uIdx k ≠ 4 := by
  intro h; have := congrArg Fin.val h; simp [uIdx] at this; omega

/-- `Dm v i` equals `wt i * v i`. -/
theorem Dm_apply (v : St5) (i : Fin 5) : Dm v i = wt i * v i := by
  simp [Dm, matOf_apply, apply_ite (fun x : ℝ => (x : ℂ)), ite_mul]

/-- `Sm k v i` equals `if i = uIdx k then v 3 else if i = 3 then v (uIdx k) else 0`. -/
theorem Sm_apply (k : Fin 3) (v : St5) (i : Fin 5) :
    Sm k v i = if i = uIdx k then v 3 else if i = 3 then v (uIdx k) else 0 := by
  simp only [Sm, matOf_apply]
  by_cases h1 : i = uIdx k
  · subst h1; simp [uIdx_ne_three k, apply_ite (fun x : ℝ => (x : ℂ)), ite_mul]
  · by_cases h2 : i = 3
    · subst h2; simp [h1, apply_ite (fun x : ℝ => (x : ℂ)), ite_mul]
    · simp [h1, h2]

/-- `⟪Dm y, u⟫_ℂ` equals `wInner y u`. -/
theorem inner_Dm_left (y u : St5) : ⟪Dm y, u⟫_ℂ = wInner y u := by
  simp only [PiLp.inner_apply, Dm_apply, RCLike.inner_apply, wInner, map_mul,
    Complex.conj_ofReal]
  refine Finset.sum_congr rfl fun c _ => by ring

/-- The squared norm of `v` is bounded above by `wNormSq v`. -/
theorem norm_sq_le_wNormSq (v : St5) : ‖v‖ ^ 2 ≤ wNormSq v := by
  rw [EuclideanSpace.norm_sq_eq, wNormSq]
  refine Finset.sum_le_sum fun c _ => ?_
  have : 1 ≤ wt c := by unfold wt; split_ifs <;> norm_num
  nlinarith [sq_nonneg ‖v c‖]

/-- The norm of `v i` is bounded above by the norm of `v`. -/
theorem norm_apply_le (v : St5) (i : Fin 5) : ‖v i‖ ≤ ‖v‖ := PiLp.norm_apply_le v i

/-- The real part of `⟪matOf M v, v⟫_ℂ` is bounded above by `(∑ i, ∑ j, |M i j|) * ‖v‖ ^ 2`. -/
theorem re_inner_matOf_le (M : Fin 5 → Fin 5 → ℝ) (v : St5) :
    RCLike.re ⟪matOf M v, v⟫_ℂ ≤ (∑ i, ∑ j, |M i j|) * ‖v‖ ^ 2 := by
  simp only [PiLp.inner_apply, matOf_apply, RCLike.inner_apply]
  rw [map_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => (RCLike.re_le_norm (K := ℂ) _).trans ?_
  rw [norm_mul, RCLike.norm_conj, mul_comm]
  have hs : ‖∑ j, (M i j : ℂ) * v j‖ ≤ ∑ j, |M i j| * ‖v‖ := by
    refine (norm_sum_le (E := ℂ) _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (norm_apply_le v j) (abs_nonneg _)
  calc ‖∑ j, (M i j : ℂ) * v j‖ * ‖v i‖ ≤ (∑ j, |M i j| * ‖v‖) * ‖v‖ :=
        mul_le_mul hs (norm_apply_le v i) (norm_nonneg _)
          (Finset.sum_nonneg fun j _ => by positivity)
    _ = (∑ j, |M i j|) * ‖v‖ ^ 2 := by rw [Finset.sum_mul, Finset.sum_mul]; congr 1; funext j; ring

/-- If `∀ i j, M i j = M j i`, then `matOf M` is self-adjoint. -/
theorem isSelfAdjoint_matOf {M : Fin 5 → Fin 5 → ℝ} (hM : ∀ i j, M i j = M j i) :
    IsSelfAdjoint (matOf M) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro u v
  simp only [ContinuousLinearMap.coe_coe, PiLp.inner_apply, matOf_apply, RCLike.inner_apply,
    map_sum, map_mul, Complex.conj_ofReal, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [hM]
  ring

/-- `Dm` is self-adjoint. -/
theorem isSelfAdjoint_Dm : IsSelfAdjoint Dm :=
  isSelfAdjoint_matOf fun i j => by by_cases h : i = j <;> simp [h, eq_comm]

/-- `Sm k` is self-adjoint. -/
theorem isSelfAdjoint_Sm (k : Fin 3) : IsSelfAdjoint (Sm k) :=
  isSelfAdjoint_matOf fun i j => by
    congr 1
    exact propext ⟨fun h => h.symm.imp (fun h => ⟨h.2, h.1⟩) (fun h => ⟨h.2, h.1⟩),
      fun h => h.symm.imp (fun h => ⟨h.2, h.1⟩) (fun h => ⟨h.2, h.1⟩)⟩

/-- `matOf (aMat k a c) v` equals `(a : ℂ) • v + (c : ℂ) • Sm k v`. -/
theorem matOf_aMat (k : Fin 3) (a c : ℝ) (v : St5) :
    matOf (aMat k a c) v = (a : ℂ) • v + (c : ℂ) • Sm k v := by
  ext i
  rw [matOf_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, Sm_apply]
  simp only [aMat, Complex.ofReal_add, add_mul, Finset.sum_add_distrib,
    apply_ite (fun x : ℝ => (x : ℂ)), ite_mul, Complex.ofReal_zero, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, if_true, smul_eq_mul]
  congr 1
  by_cases h1 : i = uIdx k
  · subst h1; simp [uIdx_ne_three k]
  · by_cases h2 : i = 3
    · subst h2; simp [h1]
    · simp [h1, h2]

/-- `(wt i : ℂ) * Sm k v i` equals `Sm k v i`. -/
theorem wt_mul_Sm (k : Fin 3) (v : St5) (i : Fin 5) : (wt i : ℂ) * Sm k v i = Sm k v i := by
  rw [Sm_apply]
  by_cases h1 : i = uIdx k
  · subst h1; simp [wt, uIdx_ne_four k]
  · by_cases h2 : i = 3
    · subst h2; simp [wt]
    · simp [h1, h2]

/-! ### The symmetrized system -/

/-- Smoothness of the coefficients of `opE bg s`. -/
structure CoeffSmooth (bg : Background) (s : ℝ) : Prop where
  /-- `bg.Ub` is smooth. -/
  Ub : ContDiff ℝ ∞ bg.Ub
  /-- `bg.C` is smooth. -/
  C : ContDiff ℝ ∞ bg.C
  /-- `bg.Cs s` is smooth. -/
  Cs : ContDiff ℝ ∞ (bg.Cs s)
  /-- For every `X`, `bg.Cs s X` is positive. -/
  Cs_pos : ∀ X, 0 < bg.Cs s X
  /-- `bg.EC s` is smooth. -/
  EC : ContDiff ℝ ∞ (bg.EC s)
  /-- `bg.EU s` is smooth. -/
  EU : ContDiff ℝ ∞ (bg.EU s)

/-- The entries of the zero-order matrix `Z` of `opE bg s`. -/
def zEnt (bg : Background) (s : ℝ) (X : R3) : Fin 5 → Fin 5 → ℝ :=
  zMat (fun i j => fderiv ℝ bg.Ub X (e3 j) i) (div3 bg.Ub X) (bg.EC s X)
    (fun i => fderiv ℝ (bg.Cs s) X (e3 i)) (fun i => fderiv ℝ bg.C X (e3 i))
    (bg.C X / bg.Cs s X) (fun i => bg.EU s X i) bg.cv

/-- The transport speed `c_x X_k + Ū_k`. -/
def aFun (bg : Background) (k : Fin 3) (X : R3) : ℝ := bg.cx * X k + bg.Ub X k

section SD

variable {bg : Background} {s : ℝ} (h : CoeffSmooth bg s)
include h

/-- `aFun bg k` is smooth. -/
theorem contDiff_aFun (k : Fin 3) : ContDiff ℝ ∞ (aFun bg k) :=
  (contDiff_const.mul (EuclideanSpace.proj k : R3 →L[ℝ] ℝ).contDiff).add
    ((EuclideanSpace.proj k : R3 →L[ℝ] ℝ).contDiff.comp h.Ub)

/-- The map `fun X => zEnt bg s X i j` is smooth. -/
theorem contDiff_zEnt (i j : Fin 5) : ContDiff ℝ ∞ fun X => zEnt bg s X i j := by
  have hgU : ∀ a b : Fin 3, ContDiff ℝ ∞ fun X => fderiv ℝ bg.Ub X (e3 b) a := fun a b =>
    (EuclideanSpace.proj a : R3 →L[ℝ] ℝ).contDiff.comp
      ((h.Ub.fderiv_right (m := ∞) le_rfl).clm_apply contDiff_const)
  have hdiv : ContDiff ℝ ∞ fun X => div3 bg.Ub X := by
    unfold div3
    exact ContDiff.sum fun a _ => (EuclideanSpace.proj a : R3 →L[ℝ] ℝ).contDiff.comp
      ((h.Ub.fderiv_right (m := ∞) le_rfl).clm_apply contDiff_const)
  have hdCs : ∀ a : Fin 3, ContDiff ℝ ∞ fun X => fderiv ℝ (bg.Cs s) X (e3 a) := fun a =>
    (h.Cs.fderiv_right (m := ∞) le_rfl).clm_apply contDiff_const
  have hdC : ∀ a : Fin 3, ContDiff ℝ ∞ fun X => fderiv ℝ bg.C X (e3 a) := fun a =>
    (h.C.fderiv_right (m := ∞) le_rfl).clm_apply contDiff_const
  have hrat : ContDiff ℝ ∞ fun X => bg.C X / bg.Cs s X :=
    h.C.div h.Cs fun X => (h.Cs_pos X).ne'
  have hEU : ∀ a : Fin 3, ContDiff ℝ ∞ fun X => bg.EU s X a := fun a =>
    (EuclideanSpace.proj a : R3 →L[ℝ] ℝ).contDiff.comp h.EU
  have hEC := h.EC
  unfold zEnt zMat
  by_cases hi : (i : ℕ) < 3 <;> by_cases hj : (j : ℕ) < 3 <;>
    simp only [hi, hj, dite_true, dite_false]
  · by_cases hij : i = j <;> simp only [hij, if_true, if_false]
    · exact ((contDiff_const.sub (contDiff_const.mul hdiv)).sub hEC).sub (hgU _ _)
    · exact contDiff_const.sub (hgU _ _)
  · by_cases hj3 : j = 3 <;> simp only [hj3, if_true, if_false]
    · exact (contDiff_const.mul (hdCs _)).add ((contDiff_const.mul hrat).mul (hdC _))
    · exact (contDiff_const.mul hrat).mul (hdC _)
  · by_cases hi3 : i = 3 <;> simp only [hi3, if_true, if_false]
    · exact (hdCs _).neg.sub (contDiff_const.mul (hEU _))
    · exact contDiff_const.mul (hEU _)
  · by_cases hi3 : i = 3 <;> by_cases hj3 : j = 3 <;> simp only [hi3, hj3, if_true, if_false]
    · exact (contDiff_const.sub hdiv).sub (contDiff_const.mul hEC)
    · exact contDiff_const
    · exact contDiff_const.mul hEC
    · exact contDiff_const.sub hdiv

/-- The symmetrized system `(D Aₖ, D B)` (`D = diag(1, 1, 1, 1, 3/2)`), with
`SD.op W = D (opE W)`. -/
def SD : HyperbolicEquations.SymmetricSystem 3 5 where
  A k X := ((aFun bg k X : ℝ) : ℂ) • Dm + ((bg.Cs s X : ℝ) : ℂ) • Sm k
  B X := -matOf fun i j => wt i * zEnt bg s X i j
  contDiff_A k := ((Complex.ofRealCLM.contDiff.comp (contDiff_aFun h k)).smul contDiff_const).add
    ((Complex.ofRealCLM.contDiff.comp h.Cs).smul contDiff_const)
  contDiff_B := (LinearStability.contDiff_matOf' fun i j => contDiff_const.mul (contDiff_zEnt h i
      j)).neg
  isSelfAdjoint_A k X := by
    rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
    have h1 := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.1 isSelfAdjoint_Dm
    have h2 := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.1 (isSelfAdjoint_Sm k)
    intro u v
    have e1 := h1 u v
    have e2 := h2 u v
    simp only [ContinuousLinearMap.coe_coe] at e1 e2
    simp only [ContinuousLinearMap.coe_coe, add_apply,
      smul_apply, inner_add_left, inner_add_right, inner_smul_left,
      inner_smul_right, Complex.conj_ofReal, e1, e2]

/-- `(SD h).op W X` equals `Dm (opE bg s W X)`. -/
theorem SD_op (W : R3 → St5) (X : R3) : (SD h).op W X = Dm (opE bg s W X) := by
  ext i
  rw [Dm_apply]
  simp only [HyperbolicEquations.SymmetricSystem.op, SD, opE, Acoef, Zcoef]
  simp only [PiLp.add_apply, PiLp.neg_apply, WithLp.ofLp_sum, Finset.sum_apply, add_apply,
    smul_apply, PiLp.smul_apply, matOf_aMat, matOf_apply, Dm_apply, smul_eq_mul, neg_apply]
  rw [neg_add, mul_add, mul_neg, Finset.mul_sum, Finset.mul_sum, neg_neg]
  refine congrArg₂ (· + ·) ?_ ?_
  · refine congrArg Neg.neg ?_
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [mul_add, mul_left_comm (wt i : ℂ) (bg.Cs s X : ℂ), wt_mul_Sm]
    simp only [aFun]
    ring
  · refine Finset.sum_congr rfl fun x _ => ?_
    simp only [zEnt, Complex.ofReal_mul]
    ring

end SD

/-! ### The weight `⟨X⟩^η` -/

/-- Every real power of the Japanese bracket is a smooth positive weight. -/
theorem good_bracket_rpow (η : ℝ) : HyperbolicEquations.WeightedL2.Good fun X : R3 =>
    bracket X ^ η :=
  ⟨fun X => Real.rpow_pos_of_pos (bracket_pos X) η,
    contDiff_bracket.rpow_const_of_ne fun X => (bracket_pos X).ne'⟩

/-- **The weighted energy identity** for `opE`: by the K5 energy identity applied to the
`√w`-conjugate of the symmetrized system. -/
theorem re_l2Inner_opE_eq {bg : Background} {s : ℝ} (h : CoeffSmooth bg s) (η : ℝ)
    {W : R3 → St5} (hW : HyperbolicEquations.IsTest W) :
    RCLike.re (l2Inner η (opE bg s W) W) = ∫ X, bracket X ^ η * RCLike.re ⟪((1 / 2 : ℂ) •
      (SD h).divA X - (HyperbolicEquations.WeightedL2.wSys (SD h) (good_bracket_rpow η)).B X) (W X),
        W X⟫_ℂ := by
  set hg := good_bracket_rpow η
  have hV' := HyperbolicEquations.WeightedL2.isTest_sqrt_smul hg hW
  have E := (HyperbolicEquations.WeightedL2.wSys (SD h) hg).re_integral_inner_op_self hV'
  rw [HyperbolicEquations.WeightedL2.wSys_op (SD h) hg hW] at E
  have hL : (fun X => ⟪√(bracket X ^ η) • (SD h).op W X, √(bracket X ^ η) • W X⟫_ℂ) =
      fun X => ((bracket X ^ η : ℝ) : ℂ) * wInner (opE bg s W X) (W X) := by
    funext X
    have hs : √(bracket X ^ η) * √(bracket X ^ η) = bracket X ^ η :=
      Real.mul_self_sqrt (Real.rpow_pos_of_pos (bracket_pos X) η).le
    rw [SD_op, ← Complex.coe_smul, ← Complex.coe_smul, inner_smul_left, inner_smul_right,
      Complex.conj_ofReal, inner_Dm_left, ← mul_assoc, ← Complex.ofReal_mul, hs]
  have hR : (fun X => RCLike.re ⟪((1 / 2 : ℂ) •
      (HyperbolicEquations.WeightedL2.wSys (SD h) hg).divA X -
      (HyperbolicEquations.WeightedL2.wSys (SD h) hg).B X) (√(bracket X ^ η) • W X),
        √(bracket X ^ η) • W X⟫_ℂ) = fun X => bracket X ^ η * RCLike.re ⟪((1 / 2 : ℂ) •
      (SD h).divA X - (HyperbolicEquations.WeightedL2.wSys (SD h) hg).B X) (W X), W X⟫_ℂ := by
    funext X
    have hs : √(bracket X ^ η) * √(bracket X ^ η) = bracket X ^ η :=
      Real.mul_self_sqrt (Real.rpow_pos_of_pos (bracket_pos X) η).le
    rw [ContinuousLinearMap.map_smul_of_tower, ← Complex.coe_smul, ← Complex.coe_smul,
      inner_smul_left, inner_smul_right, Complex.conj_ofReal, ← mul_assoc, ← Complex.ofReal_mul,
      hs]
    simp only [RCLike.re_to_complex, Complex.re_ofReal_mul]
    rfl
  rw [hL, hR] at E
  exact E

/-! ### Pointwise algebra -/

/-- The real part of `⟪(c : ℂ) • y, v⟫_ℂ` equals `c * RCLike.re ⟪y, v⟫_ℂ`. -/
theorem re_inner_ofReal_smul (c : ℝ) (y v : St5) :
    RCLike.re ⟪(c : ℂ) • y, v⟫_ℂ = c * RCLike.re ⟪y, v⟫_ℂ := by
  rw [inner_smul_left, Complex.conj_ofReal, RCLike.re_to_complex, Complex.re_ofReal_mul]
  rfl

/-- The real part of `⟪Dm v, v⟫_ℂ` equals `wNormSq v`. -/
theorem re_inner_Dm (v : St5) : RCLike.re ⟪Dm v, v⟫_ℂ = wNormSq v := by
  rw [inner_Dm_left, wInner_self]
  simp

/-- `matOf (fun i j => -M i j)` equals `-matOf M`. -/
theorem matOf_neg (M : Fin 5 → Fin 5 → ℝ) : matOf (fun i j => -M i j) = -matOf M := by
  ext v i
  simp only [matOf_apply, neg_apply, PiLp.neg_apply, Complex.ofReal_neg, neg_mul,
    Finset.sum_neg_distrib]

/-- If `∀ i j, |M i j| ≤ c`, then `∑ i, ∑ j, |M i j|` is bounded above by `25 * c`. -/
theorem sum_abs_le_of_le {M : Fin 5 → Fin 5 → ℝ} {c : ℝ} (h : ∀ i j, |M i j| ≤ c) :
    ∑ i, ∑ j, |M i j| ≤ 25 * c := by
  calc ∑ i, ∑ j, |M i j| ≤ ∑ _i : Fin 5, ∑ _j : Fin 5, c :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => h i j
    _ = 25 * c := by simp; ring

/-- If `∀ i j, |M i j| ≤ c`, then the absolute value of `RCLike.re ⟪matOf M v, v⟫_ℂ` is bounded
above by `25 * c * ‖v‖ ^ 2`. -/
theorem abs_re_inner_matOf_le {M : Fin 5 → Fin 5 → ℝ} {c : ℝ} (h : ∀ i j, |M i j| ≤ c)
    (v : St5) : |RCLike.re ⟪matOf M v, v⟫_ℂ| ≤ 25 * c * ‖v‖ ^ 2 := by
  have h1 := (re_inner_matOf_le M v).trans
    (mul_le_mul_of_nonneg_right (sum_abs_le_of_le h) (sq_nonneg _))
  have h2 := (re_inner_matOf_le (fun i j => -M i j) v).trans
    (mul_le_mul_of_nonneg_right (sum_abs_le_of_le (c := c) fun i j => by
      rw [abs_neg]; exact h i j) (sq_nonneg _))
  rw [matOf_neg, neg_apply, inner_neg_left, map_neg] at h2
  exact abs_le.2 ⟨by linarith, h1⟩

/-- The absolute value of `RCLike.re ⟪Sm k v, v⟫_ℂ` is bounded above by `25 * ‖v‖ ^ 2`. -/
theorem abs_re_inner_Sm_le (k : Fin 3) (v : St5) : |RCLike.re ⟪Sm k v, v⟫_ℂ| ≤ 25 * ‖v‖ ^ 2 := by
  have := abs_re_inner_matOf_le (c := 1) (M := fun i j =>
    if (i = uIdx k ∧ j = 3) ∨ (i = 3 ∧ j = uIdx k) then 1 else 0)
    (fun i j => by split_ifs <;> simp) v
  simpa [Sm] using this

/-- If `bg.Ub` is smooth, then `fderiv ℝ (aFun bg k) X v` equals `bg.cx * v k + fderiv ℝ bg.Ub X v
k`. -/
theorem fderiv_aFun (bg : Background) (hU : ContDiff ℝ ∞ bg.Ub) (k : Fin 3) (X v : R3) :
    fderiv ℝ (aFun bg k) X v = bg.cx * v k + fderiv ℝ bg.Ub X v k := by
  have h1 : HasFDerivAt (fun Y : R3 => Y k) (EuclideanSpace.proj k : R3 →L[ℝ] ℝ) X :=
    (EuclideanSpace.proj k : R3 →L[ℝ] ℝ).hasFDerivAt
  have h2 : HasFDerivAt bg.Ub (fderiv ℝ bg.Ub X) X :=
    (hU.differentiable (by simp) X).hasFDerivAt
  have h3 := (h1.const_mul bg.cx).add ((EuclideanSpace.proj k : R3 →L[ℝ] ℝ).hasFDerivAt.comp X h2)
  rw [show aFun bg k = fun Y => bg.cx * Y k + bg.Ub Y k from rfl,
    HasFDerivAt.fderiv (f := fun Y : R3 => bg.cx * Y k + bg.Ub Y k) h3]
  simp

/-- `∂ₖ⟨X⟩^η / (2⟨X⟩^η) = η Xₖ / (2(1 + |X|²))`. -/
theorem pdw_bracket (η : ℝ) (k : Fin 3) (X : R3) :
    HyperbolicEquations.WeightedL2.pdw (fun Y : R3 => bracket Y ^ η) k X / (2 * bracket X ^ η) =
      η * X k / (2 * (1 + ‖X‖ ^ 2)) := by
  unfold HyperbolicEquations.WeightedL2.pdw
  rw [fderiv_bracket_rpow]
  have hj := bracket_pos X
  have hin : inner ℝ X (EuclideanSpace.single k (1 : ℝ)) = X k := by
    simp [EuclideanSpace.inner_single_right]
  rw [hin, Real.rpow_sub_one hj.ne', ← bracket_sq]
  have hp : 0 < bracket X ^ η := Real.rpow_pos_of_pos hj η
  field_simp

/-- `matOf (fun i j => M i j + N i j)` equals `matOf M + matOf N`. -/
theorem matOf_add (M N : Fin 5 → Fin 5 → ℝ) :
    matOf (fun i j => M i j + N i j) = matOf M + matOf N := by
  ext v i
  simp only [matOf_apply, add_apply, PiLp.add_apply, Complex.ofReal_add, add_mul,
    Finset.sum_add_distrib]

/-- `matOf (fun i j => c * (if i = j then wt i else 0))` equals `(c : ℂ) • Dm`. -/
theorem matOf_diag (c : ℝ) : matOf (fun i j => c * (if i = j then wt i else 0)) =
    (c : ℂ) • Dm := by
  simp only [matOf, Dm, Finset.smul_sum, smul_smul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> simp

/-- The error of the zero-order part relative to `3c̄_v D`. -/
def zErr (bg : Background) (s : ℝ) (X : R3) : ℝ :=
  ∑ i, ∑ j, |wt i * zEnt bg s X i j - 3 * bg.cv * (if i = j then wt i else 0)|

/-- The real part of `⟪matOf (fun i j => wt i * zEnt bg s X i j) v, v⟫_ℂ` is bounded above by `3 *
bg.cv * wNormSq v + 25 * zErr bg s X * ‖v‖ ^ 2`. -/
theorem re_inner_zero_order_le (bg : Background) (s : ℝ) (X : R3) (v : St5) :
    RCLike.re ⟪matOf (fun i j => wt i * zEnt bg s X i j) v, v⟫_ℂ ≤
      3 * bg.cv * wNormSq v + 25 * zErr bg s X * ‖v‖ ^ 2 := by
  have hsplit : (fun i j => wt i * zEnt bg s X i j) = fun i j =>
      3 * bg.cv * (if i = j then wt i else 0) +
        (wt i * zEnt bg s X i j - 3 * bg.cv * (if i = j then wt i else 0)) := by
    funext i j; ring
  rw [hsplit, matOf_add, matOf_diag, add_apply, inner_add_left, map_add,
    smul_apply, inner_smul_left, Complex.conj_ofReal,
    RCLike.re_to_complex, Complex.re_ofReal_mul, ← RCLike.re_to_complex, re_inner_Dm]
  have := abs_re_inner_matOf_le (c := zErr bg s X)
    (M := fun i j => wt i * zEnt bg s X i j - 3 * bg.cv * (if i = j then wt i else 0))
    (fun i j => Finset.single_le_sum (f := fun j => |wt i * zEnt bg s X i j -
        3 * bg.cv * (if i = j then wt i else 0)|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
      |>.trans (Finset.single_le_sum (f := fun i => ∑ j, |wt i * zEnt bg s X i j -
        3 * bg.cv * (if i = j then wt i else 0)|) (fun _ _ => Finset.sum_nonneg fun _ _ =>
          abs_nonneg _) (Finset.mem_univ i))) v
  linarith [le_abs_self (RCLike.re ⟪matOf (fun i j => wt i * zEnt bg s X i j -
    3 * bg.cv * (if i = j then wt i else 0)) v, v⟫_ℂ)]


section SDbound

variable {bg : Background} {s : ℝ} (h : CoeffSmooth bg s)
include h

/-- `fderiv ℝ ((SD h).A k) X v` equals `((fderiv ℝ (aFun bg k) X v : ℝ) : ℂ) • Dm + ((fderiv ℝ
(bg.Cs s) X v : ℝ) : ℂ) • Sm k`. -/
theorem fderiv_SDA (k : Fin 3) (X v : R3) :
    fderiv ℝ ((SD h).A k) X v = ((fderiv ℝ (aFun bg k) X v : ℝ) : ℂ) • Dm +
      ((fderiv ℝ (bg.Cs s) X v : ℝ) : ℂ) • Sm k := by
  have ha := ((contDiff_aFun h k).differentiable (by simp) X).hasFDerivAt
  have hc := (h.Cs.differentiable (by simp) X).hasFDerivAt
  have H := ((Complex.ofRealCLM.hasFDerivAt.comp X ha).smul_const Dm).add
    ((Complex.ofRealCLM.hasFDerivAt.comp X hc).smul_const (Sm k))
  rw [HasFDerivAt.fderiv (f := (SD h).A k) H]
  simp only [add_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply]

end SDbound

/-- The pointwise error in the weighted `L²` energy identity. -/
def errFun (bg : Background) (s η : ℝ) (X : R3) : ℝ :=
  1 / 2 * |div3 bg.Ub X| + |η| * |bg.cx| / (2 * (1 + ‖X‖ ^ 2)) +
    |η| * |inner ℝ X (bg.Ub X)| / (2 * (1 + ‖X‖ ^ 2)) +
    25 * (1 / 2 * ∑ k : Fin 3, |fderiv ℝ (bg.Cs s) X (e3 k)| +
      ∑ k : Fin 3, |η * X k / (2 * (1 + ‖X‖ ^ 2))| * |bg.Cs s X| + zErr bg s X)

/-- `zErr bg s X` is nonnegative. -/
theorem zErr_nonneg (bg : Background) (s : ℝ) (X : R3) : 0 ≤ zErr bg s X :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _

section SDbound2

variable {bg : Background} {s : ℝ} (h : CoeffSmooth bg s)
include h

/-- The real part of `⟪(SD h).A k X v, v⟫_ℂ` equals `aFun bg k X * wNormSq v + bg.Cs s X *
RCLike.re ⟪Sm k v, v⟫_ℂ`. -/
theorem re_inner_SDA (k : Fin 3) (X : R3) (v : St5) :
    RCLike.re ⟪(SD h).A k X v, v⟫_ℂ =
      aFun bg k X * wNormSq v + bg.Cs s X * RCLike.re ⟪Sm k v, v⟫_ℂ := by
  change RCLike.re ⟪(((aFun bg k X : ℝ) : ℂ) • Dm + ((bg.Cs s X : ℝ) : ℂ) • Sm k) v, v⟫_ℂ = _
  rw [add_apply, smul_apply, smul_apply, inner_add_left, map_add, re_inner_ofReal_smul,
    re_inner_ofReal_smul, re_inner_Dm]

/-- The real part of `⟪(SD h).divA X v, v⟫_ℂ` expands as the sum `∑ k : Fin 3, ((bg.cx + fderiv ℝ
bg.Ub X (e3 k) k) * wNormSq v + fderiv ℝ (bg.Cs s) X (e3 k) * RCLike.re ⟪Sm k v, v⟫_ℂ)`. -/
theorem re_inner_divA (X : R3) (v : St5) :
    RCLike.re ⟪(SD h).divA X v, v⟫_ℂ = ∑ k : Fin 3, ((bg.cx + fderiv ℝ bg.Ub X (e3 k) k) *
      wNormSq v + fderiv ℝ (bg.Cs s) X (e3 k) * RCLike.re ⟪Sm k v, v⟫_ℂ) := by
  simp only [HyperbolicEquations.SymmetricSystem.divA, sum_apply,
    sum_inner, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [fderiv_SDA h, fderiv_aFun bg h.Ub]
  rw [add_apply, smul_apply, smul_apply, inner_add_left, map_add, re_inner_ofReal_smul,
    re_inner_ofReal_smul, re_inner_Dm]
  simp [e3]

/-- **Pointwise bound** of the energy density `Re⟨(½ div A − B̃)v, v⟩` (weight `⟨X⟩^η`). -/
theorem re_inner_N_le (η : ℝ) (X : R3) (v : St5) :
    RCLike.re ⟪((1 / 2 : ℂ) • (SD h).divA X -
      (HyperbolicEquations.WeightedL2.wSys (SD h) (good_bracket_rpow η)).B X) v, v⟫_ℂ ≤
      (3 * bg.cv + bg.cx / 2 * (η + 3) + errFun bg s η X) * wNormSq v := by
  set J := 1 + ‖X‖ ^ 2 with hJ
  have hJpos : 0 < J := by positivity
  set Wn := wNormSq v
  set Vn := ‖v‖ ^ 2
  have hVW : Vn ≤ Wn := norm_sq_le_wNormSq v
  have hV0 : 0 ≤ Vn := sq_nonneg _
  set r : Fin 3 → ℝ := fun k => η * X k / (2 * J) with hr
  have hB : (HyperbolicEquations.WeightedL2.wSys (SD h) (good_bracket_rpow η)).B X =
      -matOf (fun i j => wt i * zEnt bg s X i j) -
        ∑ k, r k • (SD h).A k X := by
    change (SD h).B X - ∑ k, (HyperbolicEquations.WeightedL2.pdw (fun Y : R3 => bracket Y ^ η) k X /
      (2 * bracket X ^ η)) • (SD h).A k X = _
    simp only [pdw_bracket, r, J]
    rfl
  have expand : RCLike.re ⟪((1 / 2 : ℂ) • (SD h).divA X -
      (HyperbolicEquations.WeightedL2.wSys (SD h) (good_bracket_rpow η)).B X) v, v⟫_ℂ =
      1 / 2 * RCLike.re ⟪(SD h).divA X v, v⟫_ℂ +
        RCLike.re ⟪matOf (fun i j => wt i * zEnt bg s X i j) v, v⟫_ℂ +
        ∑ k, r k * RCLike.re ⟪(SD h).A k X v, v⟫_ℂ := by
    rw [hB]
    simp only [sub_apply, smul_apply, neg_apply, sum_apply,
      inner_sub_left, inner_smul_left, sum_inner, map_sub, map_sum,
      inner_neg_left, map_neg]
    have e2 : ∀ x, RCLike.re ⟪r x • (SD h).A x X v, v⟫_ℂ =
        r x * RCLike.re ⟪(SD h).A x X v, v⟫_ℂ := fun x => by
      rw [← Complex.coe_smul, re_inner_ofReal_smul]
    have e1 : (starRingEnd ℂ) (1 / 2) = ((1 / 2 : ℝ) : ℂ) := by
      rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring, Complex.conj_ofReal]
    have e3 : RCLike.re (((1 / 2 : ℝ) : ℂ) * ⟪(SD h).divA X v, v⟫_ℂ) =
        1 / 2 * RCLike.re ⟪(SD h).divA X v, v⟫_ℂ := by
      rw [RCLike.re_to_complex, Complex.re_ofReal_mul]; rfl
    rw [e1, e3]
    simp only [e2]
    ring
  have hW0 : 0 ≤ Wn := wNormSq_nonneg v
  rw [expand, re_inner_divA h]
  simp only [re_inner_SDA h]
  have hZ := re_inner_zero_order_le bg s X v
  set Sk : Fin 3 → ℝ := fun k => RCLike.re ⟪Sm k v, v⟫_ℂ with hSk
  have hS : ∀ k, |Sk k| ≤ 25 * Vn := fun k => abs_re_inner_Sm_le k v
  have hsum1 : ∑ k : Fin 3, fderiv ℝ (bg.Cs s) X (e3 k) * Sk k ≤
      (∑ k : Fin 3, |fderiv ℝ (bg.Cs s) X (e3 k)|) * (25 * Vn) := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun k _ => (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hS k) (abs_nonneg _)
  have hsum2 : ∑ k : Fin 3, r k * (bg.Cs s X * Sk k) ≤
      (∑ k : Fin 3, |η * X k / (2 * (1 + ‖X‖ ^ 2))| * |bg.Cs s X|) * (25 * Vn) := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun k _ => (le_abs_self _).trans ?_
    rw [abs_mul, abs_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left (hS k) (by positivity)
  have hdiv : div3 bg.Ub X = ∑ k : Fin 3, fderiv ℝ bg.Ub X (e3 k) k := rfl
  have hnorm : ‖X‖ ^ 2 = ∑ k : Fin 3, X k * X k := by
    rw [EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun k _ => by rw [Real.norm_eq_abs, sq_abs, sq]
  have hinner : inner ℝ X (bg.Ub X) = ∑ k : Fin 3, X k * bg.Ub X k := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    exact Finset.sum_congr rfl fun k _ => by ring
  set T1 := 1 / 2 * div3 bg.Ub X - η * bg.cx / (2 * J) + η * inner ℝ X (bg.Ub X) / (2 * J)
  have hA : ∑ k : Fin 3, (1 / 2 * ((bg.cx + fderiv ℝ bg.Ub X (e3 k) k) * Wn) +
      r k * (aFun bg k X * Wn)) = (bg.cx / 2 * (η + 3) + T1) * Wn := by
    simp only [T1, hdiv, hinner, r, aFun]
    have hJ' : J = 1 + (X 0 * X 0 + X 1 * X 1 + X 2 * X 2) := by
      rw [hJ, hnorm, Fin.sum_univ_three]
    simp only [Fin.sum_univ_three]
    field_simp
    rw [hJ']
    ring
  have hT1 : T1 ≤ 1 / 2 * |div3 bg.Ub X| + |η| * |bg.cx| / (2 * (1 + ‖X‖ ^ 2)) +
      |η| * |inner ℝ X (bg.Ub X)| / (2 * (1 + ‖X‖ ^ 2)) := by
    have h2J : 0 < 2 * J := by positivity
    have a1 : 1 / 2 * div3 bg.Ub X ≤ 1 / 2 * |div3 bg.Ub X| := by
      linarith [le_abs_self (div3 bg.Ub X)]
    have a2 : -(η * bg.cx / (2 * J)) ≤ |η| * |bg.cx| / (2 * J) := by
      rw [← abs_mul, show -(η * bg.cx / (2 * J)) = -(η * bg.cx) / (2 * J) by ring]
      exact div_le_div_of_nonneg_right (neg_le_abs _) h2J.le
    have a3 : η * inner ℝ X (bg.Ub X) / (2 * J) ≤ |η| * |inner ℝ X (bg.Ub X)| / (2 * J) := by
      rw [← abs_mul]
      exact div_le_div_of_nonneg_right (le_abs_self _) h2J.le
    simp only [T1]
    linarith
  have hT1W := mul_le_mul_of_nonneg_right hT1 hW0
  have hK1 : 0 ≤ ∑ k : Fin 3, |fderiv ℝ (bg.Cs s) X (e3 k)| :=
    Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hK2 : 0 ≤ ∑ k : Fin 3, |η * X k / (2 * (1 + ‖X‖ ^ 2))| * |bg.Cs s X| :=
    Finset.sum_nonneg fun _ _ => by positivity
  have hz := zErr_nonneg bg s X
  have hVW1 := mul_le_mul_of_nonneg_left hVW (a := 1 / 2 * ∑ k : Fin 3,
    |fderiv ℝ (bg.Cs s) X (e3 k)| + ∑ k : Fin 3, |η * X k / (2 * (1 + ‖X‖ ^ 2))| *
      |bg.Cs s X| + zErr bg s X) (by positivity)
  simp only [errFun]
  calc _ = ∑ k : Fin 3, (1 / 2 * ((bg.cx + fderiv ℝ bg.Ub X (e3 k) k) * Wn) +
          r k * (aFun bg k X * Wn)) + 1 / 2 * ∑ k : Fin 3, fderiv ℝ (bg.Cs s) X (e3 k) * Sk k +
          ∑ k : Fin 3, r k * (bg.Cs s X * Sk k) +
          RCLike.re ⟪matOf (fun i j => wt i * zEnt bg s X i j) v, v⟫_ℂ := by
        simp only [Fin.sum_univ_three, Sk, Wn]
        ring
    _ ≤ _ := by
        rw [hA]
        have hZ' : RCLike.re ⟪matOf (fun i j => wt i * zEnt bg s X i j) v, v⟫_ℂ ≤
          3 * bg.cv * Wn + 25 * zErr bg s X * Vn := hZ
        nlinarith [hsum1, hsum2, hZ', hT1W, hVW1]

end SDbound2

/-! ### The integrated estimate -/

/-- If `W` has compact support and `∀ X, W X = 0 → f X = 0`, then `f` has compact support. -/
theorem hasCompactSupport_of_zero {f : R3 → ℝ} {W : R3 → St5} (hW : HasCompactSupport W)
    (h : ∀ X, W X = 0 → f X = 0) : HasCompactSupport f :=
  hW.mono fun X hX hW0 => hX (h X hW0)

/-- **Weighted `L²` estimate** (4.16) for `opE`, with the error controlled by any continuous
majorant `E` of `errFun`. -/
theorem re_l2Inner_opE_le {bg : Background} {s : ℝ} (h : CoeffSmooth bg s) (η : ℝ)
    {W : R3 → St5} (hW : HyperbolicEquations.IsTest W) {E : R3 → ℝ} (hE : Continuous E)
    (hErr : ∀ X, errFun bg s η X ≤ E X) :
    RCLike.re (l2Inner η (opE bg s W) W) ≤
      ∫ X, (3 * bg.cv + bg.cx / 2 * (η + 3) + E X) * bracket X ^ η * wNormSq (W X) := by
  rw [re_l2Inner_opE_eq h η hW]
  set S := HyperbolicEquations.WeightedL2.wSys (SD h) (good_bracket_rpow η)
  have hcA : Continuous fun X => (SD h).divA X := by
    unfold HyperbolicEquations.SymmetricSystem.divA
    exact continuous_finsetSum _ fun k _ =>
      (((SD h).contDiff_A k).continuous_fderiv (by simp)).clm_apply continuous_const
  have hcB : Continuous fun X => S.B X := S.contDiff_B.continuous
  have hcN : Continuous fun X => (1 / 2 : ℂ) • (SD h).divA X - S.B X :=
    (hcA.const_smul (1 / 2 : ℂ)).sub hcB
  have hcW := hW.1.continuous
  have hj := continuous_bracket_rpow (E := R3) η
  refine integral_mono ?_ ?_ fun X => ?_
  · refine Continuous.integrable_of_hasCompactSupport (hj.mul (RCLike.continuous_re.comp
      ((hcN.clm_apply hcW).inner hcW))) (hasCompactSupport_of_zero hW.2 fun X h0 => ?_)
    simp [h0]
  · refine Continuous.integrable_of_hasCompactSupport (((continuous_const.add hE).mul hj).mul
      (by unfold wNormSq; fun_prop)) (hasCompactSupport_of_zero hW.2 fun X h0 => ?_)
    simp [h0, wNormSq]
  · have hp : 0 ≤ bracket X ^ η := (Real.rpow_pos_of_pos (bracket_pos X) η).le
    have h1 := re_inner_N_le h η X (W X)
    have h2 : (3 * bg.cv + bg.cx / 2 * (η + 3) + errFun bg s η X) * wNormSq (W X) ≤
        (3 * bg.cv + bg.cx / 2 * (η + 3) + E X) * wNormSq (W X) :=
      mul_le_mul_of_nonneg_right (by linarith [hErr X]) (wNormSq_nonneg _)
    calc bracket X ^ η * RCLike.re ⟪((1 / 2 : ℂ) • (SD h).divA X - S.B X) (W X), W X⟫_ℂ
        ≤ bracket X ^ η * ((3 * bg.cv + bg.cx / 2 * (η + 3) + E X) * wNormSq (W X)) :=
          mul_le_mul_of_nonneg_left (h1.trans h2) hp
      _ = _ := by ring

/-! ### Decay of the error density -/

/-- The size of the zero-order terms of (3.9c) other than `3c̄_v`. -/
def zSize (gU : Fin 3 → Fin 3 → ℝ) (divU EC : ℝ) (dCs dC : Fin 3 → ℝ) (ratio : ℝ)
    (EU : Fin 3 → ℝ) : ℝ :=
  |divU| + 2 * |EC| + ∑ a, ∑ b, |gU a b| + 2 * ∑ a, |dCs a| + 3 * |ratio| * ∑ a, |dC a| +
    ∑ a, |EU a|

/-- The absolute value of `zMat gU divU EC dCs dC ratio EU cv i j - (if i = j then 3 * cv else 0)`
is bounded above by `zSize gU divU EC dCs dC ratio EU`. -/
theorem abs_zMat_sub_le (gU : Fin 3 → Fin 3 → ℝ) (divU EC : ℝ) (dCs dC : Fin 3 → ℝ)
    (ratio : ℝ) (EU : Fin 3 → ℝ) (cv : ℝ) (i j : Fin 5) :
    |zMat gU divU EC dCs dC ratio EU cv i j - (if i = j then 3 * cv else 0)| ≤
      zSize gU divU EC dCs dC ratio EU := by
  have hg : ∀ a b, |gU a b| ≤ ∑ a, ∑ b, |gU a b| := fun a b =>
    (Finset.single_le_sum (f := fun b => |gU a b|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ b)).trans (Finset.single_le_sum (f := fun a => ∑ b, |gU a b|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ a))
  have hs : ∀ (f : Fin 3 → ℝ) a, |f a| ≤ ∑ a, |f a| := fun f a =>
    Finset.single_le_sum (f := fun a => |f a|) (fun _ _ => abs_nonneg _) (Finset.mem_univ a)
  have n1 : 0 ≤ ∑ a, ∑ b, |gU a b| := Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => abs_nonneg _
  have n2 : ∀ f : Fin 3 → ℝ, 0 ≤ ∑ a, |f a| := fun f => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hr : ∀ a, |ratio * dC a| ≤ |ratio| * ∑ a, |dC a| := fun a => by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hs dC a) (abs_nonneg _)
  have hra := abs_nonneg ratio
  have hd := abs_nonneg divU
  have he := abs_nonneg EC
  have hrn : 0 ≤ |ratio| * ∑ a, |dC a| := mul_nonneg hra (n2 dC)
  unfold zSize zMat
  by_cases hi : (i : ℕ) < 3 <;> by_cases hj : (j : ℕ) < 3 <;>
    simp only [hi, hj, dite_true, dite_false]
  · by_cases hij : i = j <;> simp only [hij, if_true, if_false]
    · have := hg ⟨j, hj⟩ ⟨j, hj⟩
      rw [abs_le]
      constructor <;> nlinarith [abs_le.1 (le_refl |divU|), abs_le.1 (le_refl |EC|),
        abs_le.1 (le_refl |gU ⟨j, hj⟩ ⟨j, hj⟩|), n2 dCs, n2 EU]
    · have := hg ⟨i, hi⟩ ⟨j, hj⟩
      rw [abs_le]
      constructor <;> nlinarith [abs_le.1 (le_refl |gU ⟨i, hi⟩ ⟨j, hj⟩|), n2 dCs, n2 EU]
  · have hij : i ≠ j := fun h => hj (h ▸ hi)
    simp only [hij, if_false, sub_zero]
    by_cases hj3 : j = 3 <;> simp only [hj3, if_true, if_false]
    · have := hs dCs ⟨i, hi⟩
      have := hr ⟨i, hi⟩
      rw [abs_le]
      constructor <;> nlinarith [abs_le.1 (le_refl |dCs ⟨i, hi⟩|),
        abs_le.1 (le_refl |ratio * dC ⟨i, hi⟩|), n2 EU]
    · have := hr ⟨i, hi⟩
      rw [abs_le]
      constructor <;> nlinarith [abs_le.1 (le_refl |ratio * dC ⟨i, hi⟩|), n2 EU, n2 dCs]
  · have hij : i ≠ j := fun h => hi (h ▸ hj)
    simp only [hij, if_false, sub_zero]
    by_cases hi3 : i = 3 <;> simp only [hi3, if_true, if_false]
    · have := hs dCs ⟨j, hj⟩
      have := hs EU ⟨j, hj⟩
      rw [abs_le]
      constructor <;> nlinarith [abs_le.1 (le_refl |dCs ⟨j, hj⟩|),
        abs_le.1 (le_refl |EU ⟨j, hj⟩|)]
    · have := hs EU ⟨j, hj⟩
      rw [abs_le]
      constructor <;> nlinarith [abs_le.1 (le_refl |EU ⟨j, hj⟩|), n2 dCs]
  · by_cases hi3 : i = 3 <;> by_cases hj3 : j = 3
    · subst hi3; subst hj3
      simp only [if_true]
      rw [abs_le]
      constructor <;> nlinarith [abs_le.1 (le_refl |divU|), abs_le.1 (le_refl |EC|), n2 dCs, n2 EU]
    · subst hi3
      have hne : (3 : Fin 5) = j ↔ False := ⟨fun h => hj3 h.symm, False.elim⟩
      simp only [hj3, hne, if_true, if_false, sub_zero, abs_zero]
      nlinarith [n2 dCs, n2 EU]
    · have hne : i ≠ j := by rw [hj3]; exact hi3
      simp only [hi3, hj3, if_true, if_false, sub_zero]
      rw [abs_le]
      constructor <;> nlinarith [abs_le.1 (le_refl |EC|), n2 dCs, n2 EU]
    · have heq : i = j := by
        apply Fin.ext
        have h1 : (i : ℕ) ≠ 3 := fun h => hi3 (Fin.ext h)
        have h2 : (j : ℕ) ≠ 3 := fun h => hj3 (Fin.ext h)
        omega
      simp only [hj3, heq, if_true, if_false]
      rw [abs_le]
      constructor <;> nlinarith [abs_le.1 (le_refl |divU|), n2 dCs, n2 EU]

/-- `zErr bg s X` is bounded above by `25 * (3 / 2 * zSize (fun i j => fderiv ℝ bg.Ub X (e3 j) i)
(div3 bg.Ub X) (bg.EC s X) (fun i => fderiv ℝ (bg.Cs s) X (e3 i)) (fun i => fderiv ℝ bg.C X (e3
i)) (bg.C X / bg.Cs s X) (fun i => bg.EU s X i))`. -/
theorem zErr_le (bg : Background) (s : ℝ) (X : R3) :
    zErr bg s X ≤ 25 * (3 / 2 * zSize (fun i j => fderiv ℝ bg.Ub X (e3 j) i) (div3 bg.Ub X)
      (bg.EC s X) (fun i => fderiv ℝ (bg.Cs s) X (e3 i)) (fun i => fderiv ℝ bg.C X (e3 i))
      (bg.C X / bg.Cs s X) (fun i => bg.EU s X i)) := by
  unfold zErr
  refine sum_abs_le_of_le fun i j => ?_
  have hw : 0 < wt i := wt_pos i
  have hw' : wt i ≤ 3 / 2 := by unfold wt; split_ifs <;> norm_num
  rw [show wt i * zEnt bg s X i j - 3 * bg.cv * (if i = j then wt i else 0) =
      wt i * (zEnt bg s X i j - (if i = j then 3 * bg.cv else 0)) by split_ifs <;> ring,
    abs_mul, abs_of_pos hw]
  have h1 := abs_zMat_sub_le (fun i j => fderiv ℝ bg.Ub X (e3 j) i) (div3 bg.Ub X) (bg.EC s X)
    (fun i => fderiv ℝ (bg.Cs s) X (e3 i)) (fun i => fderiv ℝ bg.C X (e3 i))
    (bg.C X / bg.Cs s X) (fun i => bg.EU s X i) bg.cv i j
  have h0 := (abs_nonneg _).trans h1
  exact (mul_le_mul_of_nonneg_left h1 hw.le).trans (mul_le_mul_of_nonneg_right hw' h0)

/-- The absolute value of `fderiv ℝ f X (e3 k) i` is bounded above by the norm of `fderiv ℝ f X`.
-/
theorem abs_fderiv_vec_le {f : R3 → R3} (X : R3) (k i : Fin 3) :
    |fderiv ℝ f X (e3 k) i| ≤ ‖fderiv ℝ f X‖ := by
  rw [← Real.norm_eq_abs]
  refine (PiLp.norm_apply_le _ i).trans ((ContinuousLinearMap.le_opNorm _ _).trans ?_)
  simp [e3]

/-- The absolute value of `fderiv ℝ f X (e3 k)` is bounded above by the norm of `fderiv ℝ f X`. -/
theorem abs_fderiv_scalar_le {f : R3 → ℝ} (X : R3) (k : Fin 3) :
    |fderiv ℝ f X (e3 k)| ≤ ‖fderiv ℝ f X‖ := by
  rw [← Real.norm_eq_abs]
  refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
  simp [e3]

/-- The absolute value of `div3 f X` is bounded above by `3 * ‖fderiv ℝ f X‖`. -/
theorem abs_div3_le {f : R3 → R3} (X : R3) : |div3 f X| ≤ 3 * ‖fderiv ℝ f X‖ := by
  unfold div3
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum fun k _ => abs_fderiv_vec_le (f := f) X k k).trans ?_
  simp

/-- The constant of `errFun_le`. -/
def errConst (K Kη : ℝ) : ℝ := 39 * K + 38.5 * Kη * K + 937.5 * (23 + 9 * K) * K + 37.5 * Kη

/-- **Decay of the error density**: under (3.1a)-type bounds on the coefficients,
`errFun ≤ C (⟨X⟩^{−r} + ρ⟨X⟩^{−1})` (`ρ` accounts for the far-field value of `C̄_s`). -/
theorem errFun_le (bg : Background) (s η : ℝ) (X : R3) {r K Kη ρ : ℝ} (hr2 : r ≤ 2)
    (hK : 0 ≤ K) (hKη : |η| ≤ Kη) (hρ : 0 ≤ ρ) (hcx : |bg.cx| ≤ K)
    (hU1 : ‖fderiv ℝ bg.Ub X‖ ≤ K * bracket X ^ (-r))
    (hU0 : ‖bg.Ub X‖ ≤ K * bracket X ^ (1 - r))
    (hCs1 : ‖fderiv ℝ (bg.Cs s) X‖ ≤ K * bracket X ^ (-r))
    (hCs0 : |bg.Cs s X| ≤ K * bracket X ^ (1 - r) + ρ)
    (hrat : |bg.C X / bg.Cs s X| ≤ K)
    (hC1 : ‖fderiv ℝ bg.C X‖ ≤ K * bracket X ^ (-r))
    (hEC : |bg.EC s X| ≤ K * bracket X ^ (-r))
    (hEU : ‖bg.EU s X‖ ≤ K * bracket X ^ (-r)) :
    errFun bg s η X ≤ errConst K Kη * (bracket X ^ (-r) + ρ * bracket X ^ (-1 : ℝ)) := by
  have hj1 := one_le_bracket X
  have hj0 : 0 < bracket X := by linarith
  set j := bracket X with hjdef
  set G := j ^ (-r) with hG
  have hG0 : 0 ≤ G := (Real.rpow_pos_of_pos hj0 _).le
  have hKη0 : 0 ≤ Kη := (abs_nonneg η).trans hKη
  have hJ : 1 + ‖X‖ ^ 2 = j ^ 2 := (bracket_sq X).symm
  have hI : j ^ (-1 : ℝ) = 1 / j := by rw [Real.rpow_neg_one]; ring
  have hinvJ : 1 / j ^ 2 ≤ G := by
    have h := Real.rpow_le_rpow_of_exponent_le hj1 (show (-2 : ℝ) ≤ -r by linarith)
    rw [Real.rpow_neg hj0.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h
    rw [one_div]; exact h
  have h1r : j ^ (1 - r) = j * G := by
    rw [hG, show 1 - r = 1 + -r by ring, Real.rpow_add hj0, Real.rpow_one]
  have hX := norm_le_bracket X
  -- the pieces
  have t1 : 1 / 2 * |div3 bg.Ub X| ≤ 1.5 * K * G := by
    have := abs_div3_le (f := bg.Ub) X; nlinarith
  have t2 : |η| * |bg.cx| / (2 * (1 + ‖X‖ ^ 2)) ≤ 0.5 * Kη * K * G := by
    rw [hJ, div_le_iff₀ (by positivity)]
    have : |η| * |bg.cx| ≤ Kη * K := mul_le_mul hKη hcx (abs_nonneg _) hKη0
    have h2 : 1 ≤ G * j ^ 2 := by
      have := mul_le_mul_of_nonneg_right hinvJ (sq_nonneg j)
      rwa [one_div, inv_mul_cancel₀ (by positivity)] at this
    nlinarith [mul_nonneg hKη0 hK]
  have t3 : |η| * |inner ℝ X (bg.Ub X)| / (2 * (1 + ‖X‖ ^ 2)) ≤ 0.5 * Kη * K * G := by
    rw [hJ, div_le_iff₀ (by positivity)]
    have hi : |inner ℝ X (bg.Ub X)| ≤ j * (K * (j * G)) := by
      rw [← h1r]
      exact (abs_real_inner_le_norm _ _).trans (mul_le_mul hX hU0 (norm_nonneg _) hj0.le)
    have := mul_le_mul hKη hi (abs_nonneg _) hKη0
    nlinarith
  have t4 : ∑ k : Fin 3, |fderiv ℝ (bg.Cs s) X (e3 k)| ≤ 3 * (K * G) := by
    refine (Finset.sum_le_sum fun k _ => (abs_fderiv_scalar_le X k).trans hCs1).trans ?_
    simp
  have t5 : ∑ k : Fin 3, |η * X k / (2 * (1 + ‖X‖ ^ 2))| * |bg.Cs s X| ≤
      3 * (0.5 * Kη * (K * G + ρ * j ^ (-1 : ℝ))) := by
    refine (Finset.sum_le_sum (g := fun _ => 0.5 * Kη * (K * G + ρ * j ^ (-1 : ℝ)))
      fun k _ => ?_).trans (by simp)
    rw [hJ, abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * j ^ 2), hI]
    have hXk : |X k| ≤ j := (by simpa using PiLp.norm_apply_le X k : |X k| ≤ ‖X‖).trans hX
    have hc : |bg.Cs s X| ≤ K * (j * G) + ρ := h1r ▸ hCs0
    have e : |η| * |X k| / (2 * j ^ 2) ≤ Kη / (2 * j) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have := mul_le_mul hKη hXk (abs_nonneg _) hKη0
      nlinarith [abs_nonneg η, abs_nonneg (X k)]
    calc |η| * |X k| / (2 * j ^ 2) * |bg.Cs s X| ≤ Kη / (2 * j) * (K * (j * G) + ρ) :=
          mul_le_mul e hc (abs_nonneg _) (by positivity)
      _ = 0.5 * Kη * (K * G + ρ * (1 / j)) := by field_simp; ring
  have t6 : zErr bg s X ≤ 25 * (3 / 2 * ((23 + 9 * K) * K * G)) := by
    refine (zErr_le bg s X).trans ?_
    gcongr
    unfold zSize
    have a1 := abs_div3_le (f := bg.Ub) X
    have a2 : ∑ a : Fin 3, ∑ b : Fin 3, |fderiv ℝ bg.Ub X (e3 b) a| ≤ 9 * (K * G) := by
      refine (Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ =>
        (abs_fderiv_vec_le X b a).trans hU1).trans ?_
      simp; ring_nf; rfl
    have a3 : ∑ a : Fin 3, |fderiv ℝ bg.C X (e3 a)| ≤ 3 * (K * G) :=
      (Finset.sum_le_sum fun k _ => (abs_fderiv_scalar_le X k).trans hC1).trans (by simp)
    have a4 : ∑ a : Fin 3, |bg.EU s X a| ≤ 3 * (K * G) :=
      (Finset.sum_le_sum fun k _ => (by simpa using PiLp.norm_apply_le (bg.EU s X) k :
        |bg.EU s X k| ≤ ‖bg.EU s X‖).trans hEU).trans (by simp)
    have a5 : |bg.C X / bg.Cs s X| * ∑ a : Fin 3, |fderiv ℝ bg.C X (e3 a)| ≤ K * (3 * (K * G)) :=
      mul_le_mul hrat a3 (Finset.sum_nonneg fun _ _ => abs_nonneg _) hK
    nlinarith
  unfold errFun errConst
  have hKG := mul_nonneg hK hG0
  have hρI : 0 ≤ ρ * j ^ (-1 : ℝ) := mul_nonneg hρ (Real.rpow_pos_of_pos hj0 _).le
  have p1 := mul_nonneg hK hρI
  have p2 := mul_nonneg (mul_nonneg hKη0 hK) hρI
  have p3 := mul_nonneg (mul_nonneg hK hK) hρI
  have p4 := mul_nonneg hKη0 hG0
  linarith

end LinearStability
end FluidEquations.CompressibleEuler.Implosion

end
