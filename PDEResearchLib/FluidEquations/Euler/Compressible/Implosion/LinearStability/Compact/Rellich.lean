import PDEResearchLib.FluidEquations.Euler.Compressible.Implosion.LinearStability.Coercivity
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Weighted.Rellich
import Mathlib.Analysis.InnerProductSpace.Laplacian

/-!
# Proposition 4.6: the abstract Ehrling inequality and Rellich on balls

Part of `LinearStability/Compact.lean` (see there for the overview). The abstract Ehrling
inequality `exists_norm_sq_le_mul_norm_sq_add_mul_sum_inner`,
conjugation of fields (`cjL`, `cjRad`), the localized `L²` map `restrictBall`, radial and real
fields under `Δ` (`isRadialField_lap`), Green's identity for `Δᵏ`, and Rellich on `Y`
(`exists_h1_le`, `isCompactOperator_restrictBall`).
-/

open Real Set MeasureTheory
open PDEResLib (bracket bracket_pos continuous_bracket_rpow exists_le_bracket_rpow one_le_bracket)
open scoped ContDiff ComplexConjugate InnerProductSpace

noncomputable section

namespace FluidEquations.CompressibleEuler.Implosion

namespace LinearStability

variable (P : ImplodingProfile)

/-- The inclusion `X^n_{ℂ,a} → X^m_{ℂ,b}` for the weight of Lemma 4.1 (`n ≥ m`, `a ≥ b`). -/
def Phi1Weight.incl {χ : R3 → ℝ} (w : Phi1Weight P χ) (p q : XPar) (hp : p.φ1 = w.field)
    (hq : q.φ1 = w.field) {n m : ℕ} (hnm : m ≤ n) (hab : q.η ≤ p.η) : XC p n →L[ℂ] XC q m :=
  LinearStability.incl p q n m <| by
    obtain ⟨C, hC, h⟩ := xNestedness p q (hp.trans hq.symm) (by rw [hp]; exact w.comparable)
      hnm hab
    exact ⟨C, hC, h⟩

/-- The compact operator `K_{k,η} = ι ∘ K₀ ∘ ι` on `X^{2k}_{ℂ,η}`. -/
def kOnX {χ : R3 → ℝ} (w : Phi1Weight P χ) {η ϖ : ℝ} (hϖ : 0 < ϖ) (k : ℕ)
    (K0 : XC (w.par η 1 one_pos) 0 →L[ℂ] XC (w.par η 1 one_pos) (2 * k + 6)) :
    XC (w.par η ϖ hϖ) (2 * k) →L[ℂ] XC (w.par η ϖ hϖ) (2 * k) :=
  (w.incl P (w.par η 1 one_pos) (w.par η ϖ hϖ) rfl rfl (by omega) le_rfl).comp
    (K0.comp (w.incl P (w.par η ϖ hϖ) (w.par η 1 one_pos) rfl rfl (Nat.zero_le _) le_rfl))

/-! ### The abstract Ehrling inequality -/

/-- **Abstract localized Ehrling inequality.** Let `S : H → G` be bounded, `D ⊆ H` a subspace with
closure `Y`, `S|_Y` compact, and `‖Sz‖² ≤ a‖z‖²` on `Yᗮ`. Then for every `b > 0`,
`‖Sx‖² ≤ (2a + b)‖x‖² + M Σᵢ |⟨dᵢ, x⟩|²` for finitely many `dᵢ ∈ D`. -/
theorem exists_norm_sq_le_mul_norm_sq_add_mul_sum_inner {H G : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H]
    [CompleteSpace H] [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
    (S : H →L[ℂ] G) (D : Submodule ℂ H)
    (hK : IsCompactOperator (S.comp D.topologicalClosure.subtypeL)) {a : ℝ} (ha : 0 ≤ a)
    (hperp : ∀ z ∈ D.topologicalClosureᗮ, ‖S z‖ ^ 2 ≤ a * ‖z‖ ^ 2) {b : ℝ} (hb : 0 < b) :
    ∃ (N : ℕ) (d : Fin N → H) (M : ℝ), 0 ≤ M ∧ (∀ i, d i ∈ D) ∧
      ∀ x : H, ‖S x‖ ^ 2 ≤ (2 * a + b) * ‖x‖ ^ 2 + M * ∑ i, ‖⟪d i, x⟫_ℂ‖ ^ 2 := by
  set Y := D.topologicalClosure
  haveI : CompleteSpace Y := (Submodule.isClosed_topologicalClosure D).completeSpace_coe
  set J : Y →L[ℂ] G := S.comp Y.subtypeL
  -- a finite `√ε`-net of `J(unit ball)`
  set ε : ℝ := b / 8
  have hε : 0 < ε := by positivity
  obtain ⟨Sn, hSfin, hS⟩ := Metric.totallyBounded_iff.1
    ((hK.isCompact_closure_image_closedBall 1).totallyBounded.subset subset_closure)
    (Real.sqrt ε) (Real.sqrt_pos.2 hε)
  set F := Submodule.span ℂ Sn
  haveI : FiniteDimensional ℂ F := FiniteDimensional.span_of_finite ℂ hSfin
  set P := F.starProjection
  have hunit : ∀ u : Y, ‖u‖ ≤ 1 → ‖J u - P (J u)‖ ≤ Real.sqrt ε := by
    intro u hu
    have hmem : J u ∈ J '' Metric.closedBall 0 1 := ⟨u, by simpa using hu, rfl⟩
    obtain ⟨s, hs, hus⟩ := Set.mem_iUnion₂.1 (hS hmem)
    rw [Submodule.starProjection_minimal]
    refine (ciInf_le ⟨0, ?_⟩ ⟨s, Submodule.subset_span hs⟩).trans (le_of_lt ?_)
    · rintro _ ⟨z, rfl⟩; exact norm_nonneg _
    · simpa [dist_eq_norm] using hus
  have hall : ∀ y : Y, ‖J y - P (J y)‖ ≤ Real.sqrt ε * ‖y‖ := by
    intro y
    rcases eq_or_ne y 0 with rfl | hy
    · simp
    have hypos : 0 < ‖y‖ := norm_pos_iff.2 hy
    have h1 := hunit (((‖y‖⁻¹ : ℝ) : ℂ) • y) (by
      rw [norm_smul, Complex.norm_real, norm_inv, norm_norm, inv_mul_cancel₀ hypos.ne'])
    rw [map_smul, map_smul, ← smul_sub, norm_smul, Complex.norm_real, norm_inv, norm_norm] at h1
    rwa [inv_mul_le_iff₀ hypos, mul_comm] at h1
  -- an orthonormal basis of `F` and the vectors `e_i = J† b_i ∈ Y`
  set bF := stdOrthonormalBasis ℂ F
  set m := Module.finrank ℂ F
  set e : Fin m → H := fun i => ((ContinuousLinearMap.adjoint J) (bF i : G) : H)
  have heY : ∀ i, e i ∈ Y := fun i => Subtype.prop _
  have hPJ : ∀ y : Y, ‖P (J y)‖ ^ 2 = ∑ i, ‖⟪e i, (y : H)⟫_ℂ‖ ^ 2 := by
    intro y
    have h1 := bF.sum_sq_norm_inner_right (F.orthogonalProjectionOnto (J y))
    have h2 : ‖P (J y)‖ = ‖F.orthogonalProjectionOnto (J y)‖ := by
      rw [Submodule.starProjection_apply]; rfl
    rw [h2, ← h1]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]
    change ‖⟪((bF i : F) : G), J y⟫_ℂ‖ = ‖⟪((ContinuousLinearMap.adjoint J (bF i : G) : Y) : H),
      (y : H)⟫_ℂ‖
    rw [← Submodule.coe_inner, ContinuousLinearMap.adjoint_inner_left]
  -- approximations `d_i ∈ D` of `e_i`
  set ρ : ℝ := Real.sqrt (b / (16 * (m + 1)))
  have hρ : 0 < ρ := Real.sqrt_pos.2 (by positivity)
  have happ : ∀ i, ∃ d ∈ D, ‖e i - d‖ < ρ := by
    intro i
    have hcl : e i ∈ closure (D : Set H) := by
      rw [← Submodule.topologicalClosure_coe]; exact heY i
    obtain ⟨d, hd, hdist⟩ := Metric.mem_closure_iff.1 hcl ρ hρ
    exact ⟨d, hd, by rwa [dist_eq_norm] at hdist⟩
  choose d hdD hdclose using happ
  refine ⟨m, d, 8, by norm_num, hdD, fun x => ?_⟩
  -- the orthogonal decomposition `x = Prx + (x − Prx)`
  set Pr := Y.starProjection
  set y : Y := ⟨Pr x, Y.starProjection_apply_mem x⟩
  have hperpx : x - Pr x ∈ Yᗮ := Y.sub_starProjection_mem_orthogonal x
  have hpyth : ‖x‖ ^ 2 = ‖Pr x‖ ^ 2 + ‖x - Pr x‖ ^ 2 := by
    have h0 : ⟪Pr x, x - Pr x⟫_ℂ = 0 := by
      rw [inner_eq_zero_symm]
      exact Y.starProjection_inner_eq_zero x _ (Y.starProjection_apply_mem x)
    have := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (Pr x) (x - Pr x) h0
    rw [add_sub_cancel] at this
    nlinarith [this]
  have hsq : ∀ u v : G, ‖u + v‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 + 2 * ‖v‖ ^ 2 := fun u v => by
    nlinarith [norm_add_le u v, norm_nonneg u, norm_nonneg v, norm_nonneg (u + v),
      sq_nonneg (‖u‖ - ‖v‖)]
  have hsqR : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → (u + v) ^ 2 ≤ 2 * u ^ 2 + 2 * v ^ 2 := fun u v _ _ => by
    nlinarith [sq_nonneg (u - v)]
  -- `‖S x‖² ≤ 2‖S Prx‖² + 2‖S(x − Prx)‖²`
  have h1 : ‖S x‖ ^ 2 ≤ 2 * ‖J y‖ ^ 2 + 2 * (a * ‖x‖ ^ 2) := by
    have e1 : S x = J y + S (x - Pr x) := by
      change S x = S (Pr x) + S (x - Pr x); rw [← map_add, add_sub_cancel]
    rw [e1]
    refine (hsq (J y) _).trans ?_
    have := hperp _ hperpx
    have h2 : ‖x - Pr x‖ ^ 2 ≤ ‖x‖ ^ 2 := by rw [hpyth]; nlinarith [sq_nonneg ‖Pr x‖]
    nlinarith [mul_le_mul_of_nonneg_left h2 ha]
  -- `‖J y‖² ≤ 2‖P J y‖² + 2ε‖x‖²`
  have hy : ‖(y : H)‖ ≤ ‖x‖ := by
    have : ‖(y : H)‖ ^ 2 ≤ ‖x‖ ^ 2 := by
      change ‖Pr x‖ ^ 2 ≤ _; rw [hpyth]; nlinarith [sq_nonneg ‖x - Pr x‖]
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 this
  have h3 : ‖J y‖ ^ 2 ≤ 2 * ‖P (J y)‖ ^ 2 + 2 * (ε * ‖x‖ ^ 2) := by
    have h4 := hall y
    have h5 : ‖J y - P (J y)‖ ^ 2 ≤ ε * ‖x‖ ^ 2 := by
      have h6 : ‖J y - P (J y)‖ ≤ Real.sqrt ε * ‖x‖ :=
        h4.trans (mul_le_mul_of_nonneg_left (by simpa using hy) (Real.sqrt_nonneg _))
      calc ‖J y - P (J y)‖ ^ 2 ≤ (Real.sqrt ε * ‖x‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) h6 2
        _ = ε * ‖x‖ ^ 2 := by rw [mul_pow, Real.sq_sqrt hε.le]
    calc ‖J y‖ ^ 2 = ‖P (J y) + (J y - P (J y))‖ ^ 2 := by rw [add_sub_cancel]
      _ ≤ 2 * ‖P (J y)‖ ^ 2 + 2 * ‖J y - P (J y)‖ ^ 2 := hsq _ _
      _ ≤ 2 * ‖P (J y)‖ ^ 2 + 2 * (ε * ‖x‖ ^ 2) := by linarith
  -- `⟨e_i, Prx⟩ = ⟨e_i, x⟩` and the approximation
  have h7 : ∀ i, ‖⟪e i, (y : H)⟫_ℂ‖ ^ 2 ≤ 2 * ‖⟪d i, x⟫_ℂ‖ ^ 2 + 2 * (ρ ^ 2 * ‖x‖ ^ 2) := by
    intro i
    have e1 : ⟪e i, (y : H)⟫_ℂ = ⟪e i, x⟫_ℂ := by
      have := Y.starProjection_inner_eq_zero x (e i) (heY i)
      rw [inner_sub_left, sub_eq_zero] at this
      change ⟪e i, Pr x⟫_ℂ = ⟪e i, x⟫_ℂ
      rw [← inner_conj_symm, ← this, inner_conj_symm]
    rw [e1]
    have e2 : ⟪e i, x⟫_ℂ = ⟪d i, x⟫_ℂ + ⟪e i - d i, x⟫_ℂ := by rw [inner_sub_left]; ring
    have h8 : ‖⟪e i - d i, x⟫_ℂ‖ ≤ ρ * ‖x‖ :=
      (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hdclose i).le (norm_nonneg _))
    rw [e2]
    calc ‖⟪d i, x⟫_ℂ + ⟪e i - d i, x⟫_ℂ‖ ^ 2
        ≤ (‖⟪d i, x⟫_ℂ‖ + ρ * ‖x‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) ((norm_add_le _ _).trans (by linarith)) 2
      _ ≤ 2 * ‖⟪d i, x⟫_ℂ‖ ^ 2 + 2 * (ρ * ‖x‖) ^ 2 := hsqR _ _ (norm_nonneg _) (by positivity)
      _ = 2 * ‖⟪d i, x⟫_ℂ‖ ^ 2 + 2 * (ρ ^ 2 * ‖x‖ ^ 2) := by ring
  have h9 : ‖P (J y)‖ ^ 2 ≤ 2 * ∑ i, ‖⟪d i, x⟫_ℂ‖ ^ 2 + 2 * m * (ρ ^ 2 * ‖x‖ ^ 2) := by
    rw [hPJ]
    calc ∑ i, ‖⟪e i, (y : H)⟫_ℂ‖ ^ 2
        ≤ ∑ i : Fin m, (2 * ‖⟪d i, x⟫_ℂ‖ ^ 2 + 2 * (ρ ^ 2 * ‖x‖ ^ 2)) :=
          Finset.sum_le_sum fun i _ => h7 i
      _ = 2 * ∑ i, ‖⟪d i, x⟫_ℂ‖ ^ 2 + 2 * m * (ρ ^ 2 * ‖x‖ ^ 2) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]; simp; ring
  have hρ2 : ρ ^ 2 = b / (16 * (m + 1)) := Real.sq_sqrt (by positivity)
  have hm : 2 * m * (ρ ^ 2 * ‖x‖ ^ 2) * 8 ≤ b * ‖x‖ ^ 2 := by
    rw [hρ2]
    have hx2 : 0 ≤ ‖x‖ ^ 2 := by positivity
    have : (2 * m * (b / (16 * (m + 1)))) * 8 ≤ b := by
      rw [show 2 * (m : ℝ) * (b / (16 * (m + 1))) * 8 = b * (m / (m + 1)) by field_simp; ring]
      exact mul_le_of_le_one_right hb.le (div_le_one_of_le₀ (by linarith) (by positivity))
    nlinarith
  have hε8 : ε = b / 8 := rfl
  nlinarith [h1, h3, h9, hm]

/-! ### Conjugation of fields -/

section FieldConj

open HyperbolicEquations (pd)

/-- Componentwise complex conjugation on `ℂ⁵`. -/
def cjL : St5 ≃ₗᵢ[ℝ] St5 := LinearIsometryEquiv.piLpCongrRight 2 fun _ => Complex.conjLIE

/-- `cjL v c` equals the complex conjugate of `v c`. -/
@[simp] theorem cjL_apply (v : St5) (c : Fin 5) : cjL v c = conj (v c) := rfl

/-- `cjL` preserves scalar multiplication. -/
theorem cjL_smul (z : ℂ) (v : St5) : cjL (z • v) = conj z • cjL v := by ext c; simp

/-- `cjL` is an involution. -/
@[simp] theorem cjL_cjL (v : St5) : cjL (cjL v) = v := by ext c; simp

/-- Pointwise conjugation of a field. -/
def cjF (W : R3 → St5) : R3 → St5 := fun X => cjL (W X)

/-- If `W` is smooth, then `cjF W` is smooth. -/
theorem contDiff_cjF {W : R3 → St5} (hW : ContDiff ℝ ∞ W) : ContDiff ℝ ∞ (cjF W) :=
  (cjL.toContinuousLinearEquiv : St5 →L[ℝ] St5).contDiff.comp hW

/-- If `W ∈ radialTest`, then `cjF W` belongs to `radialTest`. -/
theorem cjF_mem_radialTest {W : R3 → St5} (hW : W ∈ radialTest) : cjF W ∈ radialTest := by
  obtain ⟨h1, h2, u, p, b, h⟩ := hW
  refine ⟨contDiff_cjF h1, h2.comp_left (by simp), fun r => conj (u r), fun r => conj (p r),
    fun r => conj (b r), fun X => ?_⟩
  obtain ⟨e1, e2, e3⟩ := h X
  refine ⟨fun i => ?_, ?_, ?_⟩ <;> simp [cjF, e1, e2, e3]

/-- Conjugation of radial test fields. -/
def cjRad (W : radialTest) : radialTest := ⟨cjF W, cjF_mem_radialTest W.2⟩

end FieldConj

/-! ### The localized `L²` map and the analytic inputs of the Ehrling inequality -/

section Ehrling

/-- The topological support of `f` is contained in `Metric.closedBall 0 r` if and only if the
support of `f` is contained in `Metric.closedBall 0 r`. -/
theorem tsupport_subset_closedBall_iff {F : Type*} [Zero F] {f : R3 → F} {r : ℝ} :
    tsupport f ⊆ Metric.closedBall 0 r ↔ Function.support f ⊆ Metric.closedBall 0 r :=
  ⟨fun h => (subset_tsupport f).trans h,
    fun h => closure_minimal h Metric.isClosed_closedBall⟩

/-- The radial test fields supported in `B̄(0, r)`. -/
def testsIn (r : ℝ) : Submodule ℂ radialTest where
  carrier := {W | tsupport (W : R3 → St5) ⊆ Metric.closedBall 0 r}
  zero_mem' := by
    change tsupport (0 : R3 → St5) ⊆ _
    simp
  add_mem' {V W} hV hW := by
    simp only [Set.mem_setOf_eq, tsupport_subset_closedBall_iff] at hV hW ⊢
    exact (Function.support_add _ _).trans (union_subset hV hW)
  smul_mem' c W hW := by
    simp only [Set.mem_setOf_eq, tsupport_subset_closedBall_iff] at hW ⊢
    exact (Function.support_const_smul_subset c _).trans hW

/-- The fields of `X^n_{ℂ,η}` given by test fields supported in `B̄(0, r)`. -/
def testsInX (p : XPar) (n : ℕ) (r : ℝ) : Submodule ℂ (XC p n) :=
  (testsIn r).map (ofRadL p n)

/-- `(W : R3 → St5)` belongs to $L^2$ with respect to `volume.restrict (Metric.closedBall (0 : R3)
R)`. -/
theorem memLp_ball (W : radialTest) (R : ℝ) :
    MemLp (W : R3 → St5) 2 (volume.restrict (Metric.closedBall (0 : R3) R)) :=
  W.2.1.continuous.memLp_of_hasCompactSupport W.2.2.1

/-- `∫_{B̄_R} |W|² ≲ ‖W‖²_{X^n}`. -/
theorem exists_integral_ball_le (p : XPar) (n : ℕ) (R : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ W : radialTest,
      ∫ X in Metric.closedBall 0 R, ‖(W : R3 → St5) X‖ ^ 2 ≤
        C * xNormSq p.φ1 p.η p.ϖ n W := by
  set jR : ℝ := Real.sqrt (1 + R ^ 2)
  have hjR : 1 ≤ jR := by rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt (by
    nlinarith [sq_nonneg R])
  set c : ℝ := jR ^ (-|p.η|)
  have hc : 0 < c := Real.rpow_pos_of_pos (by linarith) _
  -- the weight is `≥ c` on the ball
  have hw : ∀ X ∈ Metric.closedBall (0 : R3) R, c ≤ bracket X ^ p.η := by
    intro X hX
    have hj1 := one_le_bracket X
    have hjX : bracket X ≤ jR := by
      unfold bracket
      refine Real.sqrt_le_sqrt ?_
      rw [Metric.mem_closedBall, dist_zero_right] at hX
      nlinarith [norm_nonneg X]
    calc c = jR ^ (-|p.η|) := rfl
      _ ≤ bracket X ^ (-|p.η|) :=
          Real.rpow_le_rpow_of_nonpos (by linarith) hjX (by simp)
      _ ≤ bracket X ^ p.η := Real.rpow_le_rpow_of_exponent_le hj1 (by linarith [neg_abs_le p.η])
  -- `∫ ⟨X⟩^η w|W|² ≤ max 1 ϖ⁻¹ ‖W‖²`
  have hL : ∀ W : radialTest, ∫ X, bracket X ^ p.η * wNormSq ((W : R3 → St5) X) ≤
      max 1 p.ϖ⁻¹ * xNormSq p.φ1 p.η p.ϖ n W := by
    intro W
    have h0 := l2_density_nonneg p.η (W : R3 → St5)
    cases n with
    | zero =>
      have : xNormSq p.φ1 p.η p.ϖ 0 W = ∫ X, bracket X ^ p.η * wNormSq ((W : R3 → St5) X) := by
        simp [xNormSq, xInner, l2Inner_self]
      rw [this]
      exact le_mul_of_one_le_left h0 (le_max_left _ _)
    | succ n =>
      obtain ⟨T, hT, hTe⟩ := topInner_self p.φ1 p.η (n + 1) (W : R3 → St5)
      have : xNormSq p.φ1 p.η p.ϖ (n + 1) W =
          T + p.ϖ * ∫ X, bracket X ^ p.η * wNormSq ((W : R3 → St5) X) := by
        simp [xNormSq, xInner, hTe, l2Inner_self]
      rw [this]
      have hϖ := p.ϖ_pos
      have h1 : ∫ X, bracket X ^ p.η * wNormSq ((W : R3 → St5) X) ≤
          p.ϖ⁻¹ * (T + p.ϖ * ∫ X, bracket X ^ p.η * wNormSq ((W : R3 → St5) X)) := by
        rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hϖ.ne', one_mul]
        nlinarith [inv_pos.2 hϖ]
      exact h1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  refine ⟨c⁻¹ * max 1 p.ϖ⁻¹, by positivity, fun W => ?_⟩
  have hcW := W.2.1.continuous
  have hi : Integrable (fun X => bracket X ^ p.η * wNormSq ((W : R3 → St5) X)) :=
    ((continuous_bracket_rpow _).mul (by unfold wNormSq; fun_prop)).integrable_of_hasCompactSupport
      (W.2.2.1.mono fun X hX h0 => hX (by simp [h0, wNormSq]))
  have hi2 : Integrable (fun X => ‖(W : R3 → St5) X‖ ^ 2) :=
    (hcW.norm.pow 2).integrable_of_hasCompactSupport
      (W.2.2.1.mono fun X hX h0 => hX (by simp [h0]))
  calc ∫ X in Metric.closedBall 0 R, ‖(W : R3 → St5) X‖ ^ 2
      ≤ ∫ X in Metric.closedBall 0 R, c⁻¹ * (bracket X ^ p.η * wNormSq ((W : R3 → St5) X)) := by
        refine setIntegral_mono_on hi2.integrableOn (hi.const_mul _).integrableOn
          Metric.isClosed_closedBall.measurableSet fun X hX => ?_
        have h1 := hw X hX
        have h2 := norm_sq_le_wNormSq ((W : R3 → St5) X)
        have h3 := wNormSq_nonneg ((W : R3 → St5) X)
        rw [le_inv_mul_iff₀ hc]
        calc c * ‖(W : R3 → St5) X‖ ^ 2 ≤ bracket X ^ p.η * ‖(W : R3 → St5) X‖ ^ 2 :=
              mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
          _ ≤ bracket X ^ p.η * wNormSq ((W : R3 → St5) X) :=
              mul_le_mul_of_nonneg_left h2 (Real.rpow_pos_of_pos (bracket_pos X) _).le
    _ ≤ ∫ X, c⁻¹ * (bracket X ^ p.η * wNormSq ((W : R3 → St5) X)) :=
        setIntegral_le_integral (hi.const_mul _) (Filter.Eventually.of_forall fun X =>
          mul_nonneg (inv_pos.2 hc).le (mul_nonneg (Real.rpow_pos_of_pos (bracket_pos X) _).le
            (wNormSq_nonneg _)))
    _ = c⁻¹ * ∫ X, bracket X ^ p.η * wNormSq ((W : R3 → St5) X) := integral_const_mul _ _
    _ ≤ c⁻¹ * (max 1 p.ϖ⁻¹ * xNormSq p.φ1 p.η p.ϖ n W) :=
        mul_le_mul_of_nonneg_left (hL W) (inv_pos.2 hc).le
    _ = c⁻¹ * max 1 p.ϖ⁻¹ * xNormSq p.φ1 p.η p.ϖ n W := by ring

/-- The `L²(B̄_R)` space of `ℂ⁵`-valued fields. -/
abbrev L2Ball (R : ℝ) := Lp St5 2 (volume.restrict (Metric.closedBall (0 : R3) R))

/-- **The localized `L²` map** `X^n_{ℂ,η} → L²(B̄_R)`, the extension of `W ↦ W|_{B̄_R}`. -/
def restrictBall (p : XPar) (n : ℕ) (R : ℝ) : XC p n →L[ℂ] L2Ball R :=
  let f : PreX p n →ₗ[ℂ] L2Ball R :=
    { toFun := fun W => (memLp_ball (show radialTest from W) R).toLp _
      map_add' := fun V W => by
        rw [← MemLp.toLp_add]; rfl
      map_smul' := fun c W => by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]; rfl }
  let h := exists_integral_ball_le p n R
  (f.mkContinuous (√h.choose) fun W => by
    have h1 := h.choose_spec.2 (show radialTest from W)
    have h2 : ‖W‖ ^ 2 = xNormSq p.φ1 p.η p.ϖ n (show radialTest from W) := by
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ)]
      rfl
    have h3 : ‖f W‖ ^ 2 = ∫ X in Metric.closedBall 0 R,
        ‖((show radialTest from W) : R3 → St5) X‖ ^ 2 := by
      change ‖(memLp_ball (show radialTest from W) R).toLp _‖ ^ 2 = _
      rw [PDEResLib.norm_toLp_two_eq_sqrt_integral, Real.sq_sqrt
        (integral_nonneg fun _ => sq_nonneg _)]
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
    rw [h3, mul_pow, Real.sq_sqrt h.choose_spec.1, h2]
    exact h1).extend UniformSpace.Completion.toComplL

/-- The squared norm of `restrictBall p n R (ofRad W)` is the integral `∫ X in Metric.closedBall 0
R, ‖(W : R3 → St5) X‖ ^ 2`. -/
theorem norm_restrictBall_ofRad_sq (p : XPar) (n : ℕ) (R : ℝ) (W : radialTest) :
    ‖restrictBall p n R (ofRad W)‖ ^ 2 =
      ∫ X in Metric.closedBall 0 R, ‖(W : R3 → St5) X‖ ^ 2 := by
  have e : restrictBall p n R (ofRad W) = (memLp_ball W R).toLp _ :=
    ContinuousLinearMap.extend_eq _ UniformSpace.Completion.denseRange_coe
      (UniformSpace.Completion.isUniformInducing_coe _) _
  rw [e, PDEResLib.norm_toLp_two_eq_sqrt_integral,
    Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]

end Ehrling

section RadialLap

open HyperbolicEquations (pd)

/-- `lap` is Mathlib's Laplacian on smooth fields. -/
theorem lap_eq_laplacian {W : R3 → St5} (hW : ContDiff ℝ ∞ W) :
    lap W = Laplacian.laplacian W := by
  funext X
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis W
    (EuclideanSpace.basisFun (Fin 3) ℝ), lap_eq]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hd : Differentiable ℝ (fderiv ℝ W) :=
    (hW.fderiv_right (m := 1) (infty_ge 2)).differentiable one_ne_zero
  rw [iteratedFDeriv_two_apply]
  simp only [EuclideanSpace.basisFun_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [show pd i W = fun Y => fderiv ℝ W Y (EuclideanSpace.single i 1) from rfl,
    show pd i (fun Y => fderiv ℝ W Y (EuclideanSpace.single i 1)) X =
      fderiv ℝ (fun Y => fderiv ℝ W Y (EuclideanSpace.single i 1)) X
        (EuclideanSpace.single i 1) from rfl,
    fderiv_clm_apply (hd X) (differentiableAt_const _)]
  simp

/-- The Laplacian commutes with linear isometries of `ℝ³`. -/
theorem laplacian_comp_isometry {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (Q : R3 ≃ₗᵢ[ℝ] R3) {f : R3 → F} (hf : ContDiff ℝ ∞ f) (x : R3) :
    Laplacian.laplacian (f ∘ Q) x = Laplacian.laplacian f (Q x) := by
  set v := EuclideanSpace.basisFun (Fin 3) ℝ
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis (f ∘ Q) v,
    InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis f (v.map Q)]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := (Q.toContinuousLinearEquiv : R3 →L[ℝ] R3).iteratedFDeriv_comp_right hf x
    (i := 2) (infty_ge 2)
  rw [show (f ∘ Q) = f ∘ (Q.toContinuousLinearEquiv : R3 →L[ℝ] R3) from rfl, h,
    ContinuousMultilinearMap.compContinuousLinearMap_apply]
  congr 1
  funext j
  fin_cases j <;> simp [OrthonormalBasis.map_apply]

/-- If `W` is smooth, then `Laplacian.laplacian (l ∘ W)` equals `l ∘ Laplacian.laplacian W`. -/
theorem laplacian_clm_comp {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (l : F →L[ℝ] G) {W : R3 → F}
    (hW : ContDiff ℝ ∞ W) : Laplacian.laplacian (l ∘ W) = l ∘ Laplacian.laplacian W :=
  funext fun _ => (hW.contDiffAt.of_le (infty_ge 2)).laplacian_CLM_comp_left

/-- The `ℝ`-linear map `v ↦ (f(v_{uᵢ}))ᵢ` (velocity part). -/
def partUL (f : ℂ →L[ℝ] ℝ) : St5 →L[ℝ] R3 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => WithLp.toLp 2 fun i => f (v (uIdx i))
      map_add' := fun v w => by ext i; simp
      map_smul' := fun c v => by
        ext i
        simp only [PiLp.smul_apply, RingHom.id_apply]
        exact f.map_smul c _ }

/-- The `ℝ`-linear map `v ↦ f(v_c)`. -/
def compL (f : ℂ →L[ℝ] ℝ) (c : Fin 5) : St5 →L[ℝ] ℝ :=
  f.comp ((EuclideanSpace.proj c : St5 →L[ℂ] ℂ).restrictScalars ℝ)

/-- The Laplacian preserves rotation-equivariant real triples. -/
theorem isEqv_laplacian {U : R3 → R3} {Pf Bf : R3 → ℝ} (hU : ContDiff ℝ ∞ U)
    (hP : ContDiff ℝ ∞ Pf) (hB : ContDiff ℝ ∞ Bf) (h : IsEqv U Pf Bf) :
    IsEqv (Laplacian.laplacian U) (Laplacian.laplacian Pf) (Laplacian.laplacian Bf) := by
  intro Q X
  refine ⟨?_, ?_, ?_⟩
  · rw [← laplacian_comp_isometry Q hU X]
    have e : U ∘ Q = (Q.toContinuousLinearEquiv : R3 →L[ℝ] R3) ∘ U := funext fun Y => (h Q Y).1
    rw [e, laplacian_clm_comp _ hU]
    rfl
  · rw [← laplacian_comp_isometry Q hP X]
    have e : Pf ∘ Q = Pf := funext fun Y => (h Q Y).2.1
    rw [e]
  · rw [← laplacian_comp_isometry Q hB X]
    have e : Bf ∘ Q = Bf := funext fun Y => (h Q Y).2.2
    rw [e]

/-- Assume `IsRadT (partU Complex.reCLM V) (fun X => Complex.reCLM (V X 3)) (fun X =>
Complex.reCLM (V X 4))` and `IsRadT (partU Complex.imCLM V) (fun X => Complex.imCLM (V X 3)) (fun
X => Complex.imCLM (V X 4))`. Then `V` is radial. -/
theorem isRadialField_of_parts {V : R3 → St5}
    (h1 : IsRadT (partU Complex.reCLM V) (fun X => Complex.reCLM (V X 3))
      (fun X => Complex.reCLM (V X 4)))
    (h2 : IsRadT (partU Complex.imCLM V) (fun X => Complex.imCLM (V X 3))
      (fun X => Complex.imCLM (V X 4))) : IsRadialField V := by
  obtain ⟨u1, p1, b1, h1⟩ := h1
  obtain ⟨u2, p2, b2, h2⟩ := h2
  refine ⟨fun ξ => (u1 ξ : ℂ) + Complex.I * u2 ξ, fun ξ => (p1 ξ : ℂ) + Complex.I * p2 ξ,
    fun ξ => (b1 ξ : ℂ) + Complex.I * b2 ξ, fun X => ⟨fun i => ?_, ?_, ?_⟩⟩
  · have e1 := congrArg (fun v : R3 => v i) (h1 X).1
    have e2 := congrArg (fun v : R3 => v i) (h2 X).1
    simp only [partU, PiLp.toLp_apply, PiLp.smul_apply, smul_eq_mul, Complex.reCLM_apply,
      Complex.imCLM_apply] at e1 e2
    apply Complex.ext <;> simp [e1, e2] <;> ring
  · have e1 := (h1 X).2.1
    have e2 := (h2 X).2.1
    simp only [Complex.reCLM_apply, Complex.imCLM_apply] at e1 e2
    apply Complex.ext <;> simp [e1, e2]
  · have e1 := (h1 X).2.2
    have e2 := (h2 X).2.2
    simp only [Complex.reCLM_apply, Complex.imCLM_apply] at e1 e2
    apply Complex.ext <;> simp [e1, e2]

/-- **`Δ` preserves radial fields.** -/
theorem isRadialField_lap {V : R3 → St5} (hV : ContDiff ℝ ∞ V) (hr : IsRadialField V) :
    IsRadialField (lap V) := by
  rw [lap_eq_laplacian hV]
  have key : ∀ f : ℂ →L[ℝ] ℝ, IsRadT (partU f (Laplacian.laplacian V))
      (fun X => f (Laplacian.laplacian V X 3)) (fun X => f (Laplacian.laplacian V X 4)) := by
    intro f
    have e1 : partU f (Laplacian.laplacian V) = Laplacian.laplacian (partU f V) := by
      rw [show partU f V = partUL f ∘ V from rfl, laplacian_clm_comp _ hV]; rfl
    have e2 : ∀ c, (fun X => f (Laplacian.laplacian V X c)) =
        Laplacian.laplacian (fun X => f (V X c)) := fun c => by
      rw [show (fun X => f (V X c)) = compL f c ∘ V from rfl, laplacian_clm_comp _ hV]; rfl
    rw [e1, e2, e2]
    exact (isEqv_laplacian (contDiff_partU hV) (contDiff_part hV 3) (contDiff_part hV 4)
      (isRadT_part hr f).isEqv).isRadT
  exact isRadialField_of_parts (key Complex.reCLM) (key Complex.imCLM)

/-- **`Δ` preserves real fields.** -/
theorem isRealField_lap {V : R3 → St5} (hV : ContDiff ℝ ∞ V) (hr : IsRealField V) :
    IsRealField (lap V) := by
  intro X c
  rw [lap_eq_laplacian hV]
  have e : compL Complex.imCLM c ∘ V = 0 := funext fun Y => hr Y c
  have := congrFun (laplacian_clm_comp (compL Complex.imCLM c) hV) X
  rw [e] at this
  have h0 : Laplacian.laplacian (0 : R3 → ℝ) X = 0 := by
    simp [InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  simpa [compL, h0] using this.symm

/-- If `V` is smooth and `V` is radial, then `lapIter j V` is radial. -/
theorem isRadialField_lapIter (j : ℕ) {V : R3 → St5} (hV : ContDiff ℝ ∞ V)
    (hr : IsRadialField V) : IsRadialField (lapIter j V) := by
  induction j with
  | zero => exact hr
  | succ j ih => rw [lapIter_succ']; exact isRadialField_lap (contDiff_lapIter j hV) ih

/-- If `V` is smooth and `V` is real-valued, then `lapIter j V` is real-valued. -/
theorem isRealField_lapIter (j : ℕ) {V : R3 → St5} (hV : ContDiff ℝ ∞ V)
    (hr : IsRealField V) : IsRealField (lapIter j V) := by
  induction j with
  | zero => exact hr
  | succ j ih => rw [lapIter_succ']; exact isRealField_lap (contDiff_lapIter j hV) ih

/-- If `∀ X, a X = σ ‖X‖` and `V` is radial, then `fun X => a X • V X` is radial. -/
theorem isRadialField_smul (σ : ℝ → ℂ) {a : R3 → ℂ} (ha : ∀ X, a X = σ ‖X‖) {V : R3 → St5}
    (hr : IsRadialField V) : IsRadialField (fun X => a X • V X) := by
  simp only [ha]
  obtain ⟨u, p, b, h⟩ := hr
  refine ⟨fun ξ => σ ξ * u ξ, fun ξ => σ ξ * p ξ, fun ξ => σ ξ * b ξ,
    fun X => ⟨fun i => ?_, ?_, ?_⟩⟩
  · simp [(h X).1 i, mul_assoc]
  · simp [(h X).2.1]
  · simp [(h X).2.2]

/-- If `V` is real-valued, then `fun X => ((a X : ℝ) : ℂ) • V X` is real-valued. -/
theorem isRealField_smul {a : R3 → ℝ} {V : R3 → St5} (hr : IsRealField V) :
    IsRealField (fun X => ((a X : ℝ) : ℂ) • V X) := by
  intro X c
  simp [hr X c]

/-! ### Green's identity for `Δᵏ` -/

/-- Assume `F` is smooth, `F` has compact support, `H` is smooth, and `H` has compact support.
Then `∫ X, wInner (F X) (lap H X)` is the integral `∫ X, wInner (lap F X) (H X)`. -/
theorem integral_wInner_lap_symm {F H : R3 → St5} (hF : ContDiff ℝ ∞ F)
    (hFc : HasCompactSupport F) (hH : ContDiff ℝ ∞ H) (hHc : HasCompactSupport H) :
    ∫ X, wInner (F X) (lap H X) = ∫ X, wInner (lap F X) (H X) := by
  have h1 := integral_wInner_lap (w := fun _ => (1 : ℝ)) contDiff_const hF hFc hH
  have h2 := integral_wInner_lap (w := fun _ => (1 : ℝ)) contDiff_const hH hHc hF
  have h0 : ∀ X, fderiv ℝ (fun _ : R3 => (1 : ℝ)) X = 0 := fun X => fderiv_const_apply _
  simp only [Complex.ofReal_one, one_mul, h0] at h1 h2
  simp only [zero_apply, Complex.ofReal_zero, zero_mul,
    Finset.sum_const_zero, integral_zero, sub_zero] at h1 h2
  rw [h1]
  have e : ∀ X, wInner (lap F X) (H X) = conj (wInner (H X) (lap F X)) := fun X =>
    (conj_wInner _ _).symm
  simp_rw [e]
  rw [integral_conj, h2, map_neg, ← integral_conj]
  congr 2
  funext X
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => (conj_wInner _ _).symm

/-- Assume `F` is smooth, `F` has compact support, `H` is smooth, and `H` has compact support.
Then `∫ X, wInner (F X) (lapIter j H X)` is the integral `∫ X, wInner (lapIter j F X) (H X)`. -/
theorem integral_wInner_lapIter_symm (j : ℕ) {F H : R3 → St5} (hF : ContDiff ℝ ∞ F)
    (hFc : HasCompactSupport F) (hH : ContDiff ℝ ∞ H) (hHc : HasCompactSupport H) :
    ∫ X, wInner (F X) (lapIter j H X) = ∫ X, wInner (lapIter j F X) (H X) := by
  induction j generalizing F with
  | zero => rfl
  | succ j ih =>
    rw [lapIter_succ', integral_wInner_lap_symm hF hFc (contDiff_lapIter j hH)
      (hasCompactSupport_lapIter j hHc), ih (contDiff_lap hF) (hasCompactSupport_lap hFc)]
    rfl

/-- If `V` is real-valued and `U` is real-valued, then `fun X => V X + (c : ℂ) • U X` is
real-valued. -/
theorem isRealField_add_smul {V U : R3 → St5} (hV : IsRealField V) (hU : IsRealField U)
    (c : ℝ) : IsRealField (fun X => V X + (c : ℂ) • U X) := by
  intro X i
  simp [hV X i, hU X i]

end RadialLap

section RellichBall

/-- `‖DW‖² ≤ 3 |∇W|²` pointwise. -/
theorem norm_fderiv_sq_le_gradSq (f : R3 → St5) (X : R3) :
    ‖fderiv ℝ f X‖ ^ 2 ≤ 3 * gradSq 1 f X := by
  have h := HyperbolicEquations.SymmetricSystem.norm_sq_le_sum_norm_apply_single_sq
    (iteratedFDeriv ℝ 1 f X)
  rw [norm_iteratedFDeriv_one] at h
  simpa [gradSq] using h

/-- The real part of `topInner φ1 η (2 * k) W W` is the integral `∫ X, φ1 X ^ (2 * (2 * k)) *
bracket X ^ η * wNormSq (lapIter k W X)`. -/
theorem re_topInner_even (φ1 : R3 → ℝ) (η : ℝ) (k : ℕ) (W : R3 → St5) :
    RCLike.re (topInner φ1 η (2 * k) W W) =
      ∫ X, φ1 X ^ (2 * (2 * k)) * bracket X ^ η * wNormSq (lapIter k W X) := by
  unfold topInner
  rw [if_pos (even_two_mul k), Nat.mul_div_cancel_left k two_pos]
  simp only [wInner_self, ← Complex.ofReal_mul]
  rw [integral_complex_ofReal]
  simp

/-- On test fields, `∫ ⟨X⟩^{2+η} |∇W|² ≲ ‖W‖²_{X^{2k}_η}` (Lemmas B.2, B.3 and `φ₁ ≳ ⟨X⟩`). -/
theorem exists_Iw_one_le {χ : R3 → ℝ} (w : Phi1Weight P χ) (η : ℝ) {k : ℕ} (hk : 1 ≤ k)
    {ϖ : ℝ} (hϖ : 0 < ϖ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ W : R3 → St5, IsTestField W →
      Iw 1 η 1 W ≤ C * xNormSq w.field η ϖ (2 * k) W := by
  obtain ⟨C3, hC3⟩ := interp_B3 one_pos le_rfl η k one_pos
  obtain ⟨C2, hC2⟩ := interp_B2 one_pos le_rfl η (n := 1) (m := 2 * k) (by omega) one_pos
  obtain ⟨c, K, hc, hcK⟩ := w.comparable
  set c4 : ℝ := c ^ (4 * k)
  have hc4 : 0 < c4 := pow_pos hc _
  refine ⟨2 * c4⁻¹ + (|C3| + |C2|) * ϖ⁻¹, by positivity, fun W hW => ?_⟩
  have hB3 := hC3 W hW
  have hB2 := hC2 W hW
  set T := RCLike.re (topInner w.field η (2 * k) W W)
  set L := RCLike.re (l2Inner η W W)
  have hT0 : 0 ≤ T := re_topInner_self_nonneg _ _ _ _
  have hc := hW.1.continuous
  have hI0 : Iw 1 η 0 W ≤ L := by
    simp only [Iw, L, re_l2Inner_self]
    refine integral_mono (integrable_bracket_gradSq hW _ 0) (integrable_of_test
      ((continuous_bracket_rpow _).mul (LinearStability.continuous_wNormSq' hc)) hW.2
        fun X h0 => by simp [h0, wNormSq]) fun X => ?_
    simp only [gradSq_zero, CharP.cast_eq_zero, mul_zero, zero_mul, zero_add]
    exact mul_le_mul_of_nonneg_left (norm_sq_le_wNormSq _)
      (Real.rpow_pos_of_pos (bracket_pos X) _).le
  have hI00 : 0 ≤ Iw 1 η 0 W := Iw_nonneg _ _ _ _
  have hL0 : 0 ≤ L := hI00.trans hI0
  have hTop : ∫ X, bracket X ^ (2 * ((2 * k : ℕ) : ℝ) * 1 + η) * ‖lapIter k W X‖ ^ 2 ≤
      c4⁻¹ * T := by
    rw [show T = _ from re_topInner_even w.field η k W, ← integral_const_mul]
    have hl := contDiff_lapIter k hW.1
    have hlc := hasCompactSupport_lapIter k hW.2
    refine integral_mono (integrable_of_test ((continuous_bracket_rpow _).mul
      (hl.continuous.norm.pow 2)) hlc fun X h0 => by simp [h0])
      ((integrable_of_test (((w.contDiff_field'.continuous.pow _).mul
        (continuous_bracket_rpow _)).mul (LinearStability.continuous_wNormSq' hl.continuous)) hlc
          fun X h0 => by simp [h0, wNormSq]).const_mul _) fun X => ?_
    have hj := bracket_pos X
    have e : bracket X ^ (2 * ((2 * k : ℕ) : ℝ) * 1 + η) = bracket X ^ (4 * k) * bracket X ^ η := by
      rw [Real.rpow_add hj, ← Real.rpow_natCast]; congr 2; push_cast; ring
    have h1 : c4 * bracket X ^ (4 * k) ≤ w.field X ^ (2 * (2 * k)) := by
      rw [show 2 * (2 * k) = 4 * k by ring, ← mul_pow]
      exact pow_le_pow_left₀ (by positivity) (hcK X).1 _
    have hp : 0 ≤ bracket X ^ η := (Real.rpow_pos_of_pos hj _).le
    rw [e, le_inv_mul_iff₀ hc4]
    calc c4 * (bracket X ^ (4 * k) * bracket X ^ η * ‖lapIter k W X‖ ^ 2)
        = (c4 * bracket X ^ (4 * k)) * (bracket X ^ η * ‖lapIter k W X‖ ^ 2) := by ring
      _ ≤ w.field X ^ (2 * (2 * k)) * (bracket X ^ η * wNormSq (lapIter k W X)) :=
          mul_le_mul h1 (mul_le_mul_of_nonneg_left (norm_sq_le_wNormSq _) hp)
            (by positivity) (pow_nonneg (w.field_pos X).le _)
      _ = _ := by ring
  have hx : xNormSq w.field η ϖ (2 * k) W = T + ϖ * L := re_xInner_two_mul _ _ _ hk _ _
  have hxL : L ≤ ϖ⁻¹ * xNormSq w.field η ϖ (2 * k) W := by
    rw [hx, le_inv_mul_iff₀ hϖ]; linarith
  have hxT : T ≤ xNormSq w.field η ϖ (2 * k) W := by
    rw [hx]; nlinarith
  have hx0 : 0 ≤ xNormSq w.field η ϖ (2 * k) W := by rw [hx]; positivity
  have a1 : C3 * Iw 1 η 0 W ≤ |C3| * L :=
    (mul_le_mul_of_nonneg_right (le_abs_self _) hI00).trans
      (mul_le_mul_of_nonneg_left hI0 (abs_nonneg _))
  have a2 : C2 * Iw 1 η 0 W ≤ |C2| * L :=
    (mul_le_mul_of_nonneg_right (le_abs_self _) hI00).trans
      (mul_le_mul_of_nonneg_left hI0 (abs_nonneg _))
  have a3 : (|C3| + |C2|) * L ≤ (|C3| + |C2|) * ϖ⁻¹ * xNormSq w.field η ϖ (2 * k) W := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hxL (by positivity)
  have a4 : c4⁻¹ * T ≤ c4⁻¹ * xNormSq w.field η ϖ (2 * k) W :=
    mul_le_mul_of_nonneg_left hxT (by positivity)
  have e1 : 2 * ((2 * k : ℕ) : ℝ) * 1 + η = 2 * ((2 * k : ℕ) : ℝ) * 1 + η := rfl
  nlinarith

/-- On test fields supported in `B̄(0, r)`, `∫|W|² + ∫|DW|² ≲ ‖W‖²_{X^{2k}_η}`. -/
theorem exists_h1_le {χ : R3 → ℝ} (w : Phi1Weight P χ) (η : ℝ) {k : ℕ} (hk : 1 ≤ k)
    {ϖ : ℝ} (hϖ : 0 < ϖ) (r : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ W : R3 → St5, IsTestField W → tsupport W ⊆ Metric.closedBall 0 r →
      ∫ X, ‖W X‖ ^ 2 ≤ C * xNormSq w.field η ϖ (2 * k) W ∧
      ∫ X, ‖fderiv ℝ W X‖ ^ 2 ≤ C * xNormSq w.field η ϖ (2 * k) W := by
  obtain ⟨C1, hC10, hC1⟩ := exists_Iw_one_le P w η hk hϖ
  obtain ⟨c1, hc1, hc1b⟩ := exists_le_bracket_rpow (E := R3) (2 * ((1 : ℕ) : ℝ) * 1 + η) r
  obtain ⟨c0, hc0, hc0b⟩ := exists_le_bracket_rpow (E := R3) η r
  refine ⟨3 * c1⁻¹ * C1 + c0⁻¹ * ϖ⁻¹, by positivity, fun W hW hWs => ⟨?_, ?_⟩⟩
  · have hx : xNormSq w.field η ϖ (2 * k) W = RCLike.re (topInner w.field η (2 * k) W W) +
        ϖ * RCLike.re (l2Inner η W W) := re_xInner_two_mul _ _ _ hk _ _
    have hT0 := re_topInner_self_nonneg w.field η (2 * k) W
    have hc := hW.1.continuous
    have hL : ∫ X, ‖W X‖ ^ 2 ≤ c0⁻¹ * RCLike.re (l2Inner η W W) := by
      rw [re_l2Inner_self, ← integral_const_mul]
      refine integral_mono (integrable_of_test (hc.norm.pow 2) hW.2 fun X h0 => by simp [h0])
        ((integrable_of_test ((continuous_bracket_rpow _).mul
            (LinearStability.continuous_wNormSq' hc))
            hW.2
          fun X h0 => by simp [h0, wNormSq]).const_mul _) fun X => ?_
      by_cases hX : X ∈ tsupport W
      · have h1 := hc0b X (mem_closedBall_zero_iff.1 (hWs hX))
        rw [le_inv_mul_iff₀ hc0]
        exact mul_le_mul h1 (norm_sq_le_wNormSq _) (sq_nonneg _)
          (Real.rpow_pos_of_pos (bracket_pos X) _).le
      · rw [image_eq_zero_of_notMem_tsupport hX]
        simp [wNormSq]
    have hL0 : 0 ≤ RCLike.re (l2Inner η W W) := by
      rw [re_l2Inner_self]; exact l2_density_nonneg η W
    have e : c0⁻¹ * RCLike.re (l2Inner η W W) ≤
        c0⁻¹ * ϖ⁻¹ * xNormSq w.field η ϖ (2 * k) W := by
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [hx, le_inv_mul_iff₀ hϖ]; linarith
    have hx0 : 0 ≤ xNormSq w.field η ϖ (2 * k) W := by rw [hx]; positivity
    have : 0 ≤ 3 * c1⁻¹ * C1 * xNormSq w.field η ϖ (2 * k) W := by positivity
    nlinarith
  · have hI := hC1 W hW
    have hD : ∫ X, ‖fderiv ℝ W X‖ ^ 2 ≤ 3 * c1⁻¹ * Iw 1 η 1 W := by
      rw [Iw, ← integral_const_mul]
      refine integral_mono (PDEResLib.integrable_norm_sq_of_hasCompactSupport
        (hW.1.continuous_fderiv (by simp)) (hW.2.fderiv (𝕜 := ℝ)))
        ((integrable_bracket_gradSq hW _ 1).const_mul _) fun X => ?_
      by_cases hX : X ∈ tsupport W
      · have h1 := hc1b X (mem_closedBall_zero_iff.1 (hWs hX))
        have h2 := norm_fderiv_sq_le_gradSq W X
        have h3 := gradSq_nonneg 1 W X
        have : 3 * gradSq 1 W X ≤ 3 * c1⁻¹ * (bracket X ^ (2 * ((1 : ℕ) : ℝ) * 1 + η) *
            gradSq 1 W X) := by
          rw [mul_assoc, mul_le_mul_iff_right₀ (by norm_num : (0 : ℝ) < 3),
            le_inv_mul_iff₀ hc1]
          exact mul_le_mul_of_nonneg_right h1 h3
        exact h2.trans this
      · rw [fderiv_of_notMem_tsupport ℝ hX]
        simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
        exact mul_nonneg (by positivity) (mul_nonneg (Real.rpow_pos_of_pos (bracket_pos X) _).le
          (gradSq_nonneg _ _ _))
    have hx0 : 0 ≤ xNormSq w.field η ϖ (2 * k) W := by
      rw [xNormSq, re_xInner_two_mul _ _ _ hk]
      have := re_topInner_self_nonneg w.field η (2 * k) W
      have : 0 ≤ RCLike.re (l2Inner η W W) := by
        rw [re_l2Inner_self]; exact l2_density_nonneg η W
      positivity
    have e := mul_le_mul_of_nonneg_left hI (by positivity : (0 : ℝ) ≤ 3 * c1⁻¹)
    have : 0 ≤ c0⁻¹ * ϖ⁻¹ * xNormSq w.field η ϖ (2 * k) W := by positivity
    calc ∫ X, ‖fderiv ℝ W X‖ ^ 2 ≤ 3 * c1⁻¹ * Iw 1 η 1 W := hD
      _ ≤ 3 * c1⁻¹ * (C1 * xNormSq w.field η ϖ (2 * k) W) := e
      _ ≤ (3 * c1⁻¹ * C1 + c0⁻¹ * ϖ⁻¹) * xNormSq w.field η ϖ (2 * k) W := by
          rw [add_mul, ← mul_assoc]; linarith

/-- `restrictBall p n R (ofRad W)` equals `(memLp_ball W R).toLp _`. -/
theorem restrictBall_ofRad (p : XPar) (n : ℕ) (R : ℝ) (W : radialTest) :
    restrictBall p n R (ofRad W) = (memLp_ball W R).toLp _ :=
  ContinuousLinearMap.extend_eq _ UniformSpace.Completion.denseRange_coe
    (UniformSpace.Completion.isUniformInducing_coe _) _

end RellichBall

end LinearStability

end FluidEquations.CompressibleEuler.Implosion

end
