import PDEResearchLib.KineticTheory.Implosion.MicroLinear.Theorem63
import PDEResearchLib.KineticTheory.Implosion.MicroLinear.MacroTransportMain

/-!
# §6.5: the macro forcing `P_m[(2d_M + d̃_M)F_M]`

`projMicro_dd_FM_eq`, `deriv_ddMicro_le`, `integral_ddPoly_mu`, `macro_dM_term_le`,
`macro_dM_estimate`, `macro_transport_estimate` (Theorem 6.3, (6.8c)–(6.8d)).
-/

open MeasureTheory Real Set Finset
open PDEResLib (bracket bracket_pos continuous_bracket measurable_ofReal_bracket one_le_bracket)
open scoped RealInnerProductSpace ContDiff ENNReal

noncomputable section

namespace KineticTheory.Implosion

open FluidEquations.CompressibleEuler.Implosion (div3)

namespace Background

variable (B : Background) (Q : CollisionOperator) (Wt : SpatialWeight)

/-! ### §6.5: the macro forcing `P_m[(2d_M + d̃_M)F_M]` -/


/-- Change of variables `V = Ū + C̄_s u`: `∫ F(V̊) M₁ dV = ∫ F(u) µ(u) du`. -/
theorem integral_Vring_M1_ml (s : ℝ) (X : Vel 3) (F : Vel 3 → ℝ) :
    ∫ V, F (B.Vring s X V) * B.M1 s X V = ∫ u, F u * mu u := by
  have hC := B.Cs_pos s X
  set G : Vel 3 → ℝ := fun V => F (B.Vring s X V) * B.M1 s X V with hG
  have h1 : ∫ u, G (B.Ubar X + B.Cs s X • u) = |B.Cs s X ^ 3|⁻¹ * ∫ V, G V := by
    have := Measure.integral_comp_smul (volume : Measure (Vel 3)) (fun v => G (B.Ubar X + v))
      (B.Cs s X)
    rw [finrank_euclideanSpace_fin, integral_add_left_eq_self, smul_eq_mul] at this
    rw [this, abs_inv]
  have h2 : ∀ u, G (B.Ubar X + B.Cs s X • u) = (B.Cs s X)⁻¹ ^ 3 * (F u * mu u) := by
    intro u
    have hv : B.Vring s X (B.Ubar X + B.Cs s X • u) = u := by
      simp only [Vring, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hC.ne', one_smul]
    simp only [hG, B.M1_eq_mu, hv]; ring
  simp_rw [h2, integral_const_mul] at h1
  rw [abs_of_pos (by positivity)] at h1
  have h3 : (B.Cs s X ^ 3)⁻¹ ≠ 0 := inv_ne_zero (by positivity)
  rw [inv_pow] at h1
  exact (mul_left_cancel₀ h3 h1).symm

/-- The coefficients of `2d_M + d̃_M` as a polynomial in `V̊`
(`SpAux.dM_eq`, `SpAux.dMtilde_eq`). -/
def ddc0 (s : ℝ) (X : Vel 3) : ℝ := -3 * B.errorC s X + div3 B.Ubar X +
  3 / 2 * ⟪gradient (B.Cs s) X, (B.Cs s X)⁻¹ • B.Ubar X⟫

/-- See `ddc0`. -/
def ddc1 (s : ℝ) (X : Vel 3) : Vel 3 := (-13 / 2 : ℝ) • gradient (B.Cs s) X +
  (5 / 3 : ℝ) • B.errorU s X - (5 / 6 : ℝ) • fderiv ℝ B.Ubar X ((B.Cs s X)⁻¹ • B.Ubar X)

/-- See `ddc0`. -/
def ddc2 (s : ℝ) (X : Vel 3) : ℝ := 5 / 3 * (B.errorC s X - 1 / 3 * div3 B.Ubar X) -
  5 / 6 * ⟪gradient (B.Cs s) X, (B.Cs s X)⁻¹ • B.Ubar X⟫

/-- See `ddc0`. -/
def ddc3 (s : ℝ) (X : Vel 3) : Vel 3 := (5 / 6 : ℝ) • gradient (B.Cs s) X

/-- See `ddc0`. -/
def ddc4 (_s : ℝ) (X : Vel 3) : Vel 3 →L[ℝ] Vel 3 := (5 / 6 : ℝ) • fderiv ℝ B.Ubar X

/-- `2 * B.dM s X V + B.dMtilde s X V` equals `ddPoly (B.ddc0 s X) (B.ddc1 s X) (B.ddc2 s X)
(B.ddc3 s X) (B.ddc4 s X) (B.Vring s X V)`. -/
theorem dd_eq_ml (s : ℝ) (X V : Vel 3) : 2 * B.dM s X V + B.dMtilde s X V =
    ddPoly (B.ddc0 s X) (B.ddc1 s X) (B.ddc2 s X) (B.ddc3 s X) (B.ddc4 s X) (B.Vring s X V) := by
  rw [SpAux.dM_eq, SpAux.dMtilde_eq]
  unfold ddPoly ddc0 ddc1 ddc2 ddc3 ddc4
  simp only [inner_add_left, inner_sub_left, real_inner_smul_left, real_inner_smul_right,
    map_smul, smul_apply]
  rw [real_inner_comm (B.Vring s X V) (fderiv ℝ B.Ubar X (B.Ubar X))]
  ring

/-- `refPoly i` is continuous and grows at most polynomially in velocity. -/
theorem polyGrowth_refPoly (i : Fin 5) : PolyGrowth (refPoly i) := by
  fin_cases i
  · exact PolyGrowth.const (1 : ℝ)
  all_goals first
    | (have h : PolyGrowth fun v : Vel 3 => √kappa * ⟪EuclideanSpace.single 0 (1 : ℝ), v⟫ := by
          poly_growth
       convert h using 1; funext v; simp [refPoly, EuclideanSpace.inner_single_left]; done)
    | (have h : PolyGrowth fun v : Vel 3 => √kappa * ⟪EuclideanSpace.single 1 (1 : ℝ), v⟫ := by
          poly_growth
       convert h using 1; funext v; simp [refPoly, EuclideanSpace.inner_single_left]; done)
    | (have h : PolyGrowth fun v : Vel 3 => √kappa * ⟪EuclideanSpace.single 2 (1 : ℝ), v⟫ := by
          poly_growth
       convert h using 1; funext v; simp [refPoly, EuclideanSpace.inner_single_left]; done)
    | (have h := (((PolyGrowth.const kappa).mul ((PolyGrowth.id (d := 3)).norm.pow 2)).sub
          (PolyGrowth.const (3 : ℝ))).mul (PolyGrowth.const (√6)⁻¹)
       convert h using 1; funext v; simp [refPoly, div_eq_mul_inv])

/-- The pairings `⟨(2d_M + d̃_M)Φᵢ, Φⱼ⟩_V` as Gaussian moments of `ddPoly`. -/
theorem pairV_dd_basis_ml (s : ℝ) (X : Vel 3) (i j : Fin 5) :
    pairV (fun W => (2 * B.dM s X W + B.dMtilde s X W) * B.basis i s X W) (B.basis j s X) =
      ∫ u, ddPoly (B.ddc0 s X) (B.ddc1 s X) (B.ddc2 s X) (B.ddc3 s X) (B.ddc4 s X) u *
        (refPoly i u * refPoly j u * mu u) := by
  unfold pairV
  set F : Vel 3 → ℝ := fun u =>
    ddPoly (B.ddc0 s X) (B.ddc1 s X) (B.ddc2 s X) (B.ddc3 s X) (B.ddc4 s X) u *
      (refPoly i u * refPoly j u) with hF
  have e : ∀ W, (2 * B.dM s X W + B.dMtilde s X W) * B.basis i s X W * B.basis j s X W =
      F (B.Vring s X W) * B.M1 s X W := by
    intro W
    have hq := Real.mul_self_sqrt (B.M1_pos s X W).le
    simp only [hF, basis, B.dd_eq_ml]
    linear_combination (ddPoly (B.ddc0 s X) (B.ddc1 s X) (B.ddc2 s X) (B.ddc3 s X) (B.ddc4 s X)
      (B.Vring s X W) * refPoly i (B.Vring s X W) * refPoly j (B.Vring s X W)) * hq
  calc _ = ∫ V, F (B.Vring s X V) * B.M1 s X V :=
        integral_congr_ae (Filter.Eventually.of_forall e)
    _ = ∫ u, F u * mu u := B.integral_Vring_M1_ml s X F
    _ = _ := integral_congr_ae (Filter.Eventually.of_forall fun u => by simp only [hF]; ring)

/-- `κᵢⱼ(b) = ∫ ddPoly(b; u) pᵢ(u) pⱼ(u) µ(u) du`. -/
def kapDD (i j : Fin 5) (b0 : ℝ) (b1 : Vel 3) (b2 : ℝ) (b3 : Vel 3) (B4 : Vel 3 →L[ℝ] Vel 3) : ℝ :=
  ∫ u, ddPoly b0 b1 b2 b3 B4 u * (refPoly i u * refPoly j u * mu u)

/-- `Ψᵢ = P_m[(2d_M + d̃_M)Φᵢ]`. -/
def ddMicro (s : ℝ) (i : Fin 5) : PhaseFn :=
  B.projMicro s fun Y W => (2 * B.dM s Y W + B.dMtilde s Y W) * B.basis i s Y W

/-- `B.ddMicro s i X V` equals `√(B.M1 s X V) * (ddPoly (B.ddc0 s X) (B.ddc1 s X) (B.ddc2 s X)
(B.ddc3 s X) (B.ddc4 s X) (B.Vring s X V) * refPoly i (B.Vring s X V) - ∑ j, kapDD i j (B.ddc0 s
X) (B.ddc1 s X) (B.ddc2 s X) (B.ddc3 s X) (B.ddc4 s X) * refPoly j (B.Vring s X V))`. -/
theorem ddMicro_eq (s : ℝ) (i : Fin 5) (X V : Vel 3) : B.ddMicro s i X V = √(B.M1 s X V) *
    (ddPoly (B.ddc0 s X) (B.ddc1 s X) (B.ddc2 s X) (B.ddc3 s X) (B.ddc4 s X) (B.Vring s X V) *
        refPoly i (B.Vring s X V) -
      ∑ j, kapDD i j (B.ddc0 s X) (B.ddc1 s X) (B.ddc2 s X) (B.ddc3 s X) (B.ddc4 s X) *
        refPoly j (B.Vring s X V)) := by
  unfold ddMicro projMicro projMacro
  simp only [B.pairV_dd_basis_ml s X i, kapDD]
  simp only [basis, B.dd_eq_ml, mul_sub, Finset.mul_sum]
  congr 1
  · ring
  · exact Finset.sum_congr rfl fun j _ => by ring

/-- `B.ddMicro s i` is jointly smooth. -/
theorem sm_ddMicro (s : ℝ) (i : Fin 5) : PhaseCalc.Sm (B.ddMicro s i) := by
  choose μ0 μ2 v1 v3 T hT using fun j =>
    integral_ddPoly_mu ((polyGrowth_refPoly i).mul (polyGrowth_refPoly j))
  have hT' : ∀ j b0 b1 b2 b3 B4, kapDD i j b0 b1 b2 b3 B4 =
      b0 * μ0 j + ⟪b1, v1 j⟫ + b2 * μ2 j + ⟪b3, v3 j⟫ + T j B4 := fun j => hT j
  have e : PhaseCalc.jt (B.ddMicro s i) = fun p : Vel 3 × Vel 3 => √(B.M1 s p.1 p.2) *
      (ddPoly (B.ddc0 s p.1) (B.ddc1 s p.1) (B.ddc2 s p.1) (B.ddc3 s p.1) (B.ddc4 s p.1)
        (B.Vring s p.1 p.2) * refPoly i (B.Vring s p.1 p.2) -
      ∑ j, (B.ddc0 s p.1 * μ0 j + ⟪B.ddc1 s p.1, v1 j⟫ + B.ddc2 s p.1 * μ2 j +
        ⟪B.ddc3 s p.1, v3 j⟫ + T j (B.ddc4 s p.1)) * refPoly j (B.Vring s p.1 p.2)) :=
    funext fun p => by rw [PhaseCalc.jt, B.ddMicro_eq]; simp only [hT']
  unfold PhaseCalc.Sm; rw [e]
  have hv : ContDiff ℝ ∞ (fun p : Vel 3 × Vel 3 => B.Vring s p.1 p.2) := SpAux.contDiff_Vring B s
  have hEC := SpAux.contDiff_errorC B s
  have hEU := SpAux.contDiff_errorU B s
  have hD := SpAux.contDiff_div3 B
  have hg := contDiff_gradient (SpAux.contDiff_Cs B s)
  have hA : ContDiff ℝ ∞ (fun Y => fderiv ℝ B.Ubar Y) :=
    B.contDiff_Ubar.fderiv_right (m := ∞) le_rfl
  have hU := B.contDiff_Ubar
  have hCi : ContDiff ℝ ∞ (fun Y => (B.Cs s Y)⁻¹) :=
    (SpAux.contDiff_Cs B s).inv fun Y => (B.Cs_pos s Y).ne'
  have hS : ContDiff ℝ ∞ (fun p : Vel 3 × Vel 3 => √(B.M1 s p.1 p.2)) := FMAux.sm_sqrtM1 B s
  have hI : ContDiff ℝ ∞ (fun q : Vel 3 × Vel 3 => ⟪q.1, q.2⟫) := contDiff_inner
  have hP : ∀ j, ContDiff ℝ ∞ (refPoly j) := FMAux.contDiff_refPoly
  have h0 : ContDiff ℝ ∞ (B.ddc0 s) := by unfold ddc0; fun_prop
  have h1 : ContDiff ℝ ∞ (B.ddc1 s) := by unfold ddc1; fun_prop
  have h2 : ContDiff ℝ ∞ (B.ddc2 s) := by unfold ddc2; fun_prop
  have h3 : ContDiff ℝ ∞ (B.ddc3 s) := by unfold ddc3; fun_prop
  have h4 : ContDiff ℝ ∞ (B.ddc4 s) := by unfold ddc4; fun_prop
  unfold ddPoly
  simp only [← real_inner_self_eq_norm_sq]
  fun_prop

/-- `⟪A w, v⟫` expands as the sum `∑ k : Fin 3, w k * ⟪A (EuclideanSpace.single k 1), v⟫`. -/
theorem inner_clm_sum (A : Vel 3 →L[ℝ] Vel 3) (w v : Vel 3) :
    ⟪A w, v⟫ = ∑ k : Fin 3, w k * ⟪A (EuclideanSpace.single k 1), v⟫ := by
  conv_lhs => rw [PhaseSpace.vel_eq_sum w]
  simp only [map_sum, map_smul, sum_inner, real_inner_smul_left]

open SymCalc PhaseSpace in
/-- `Ψᵢ` is a symbol of order `C̄_s⟨X⟩⁻¹⟨V̊⟩⁵M₁^{1/2}` at the Gaussian scales. -/
theorem gsym_ddMicro (i : Fin 5) : GaussSym B Wt (fun j X V => j.1.Cs j.2 X * (bracket X)⁻¹ *
    bracket (j.1.Vring j.2 X V) ^ 3 * jv j X V ^ 2 * √(j.1.M1 j.2 X V))
    (fun j => j.1.ddMicro j.2 i) := by
  obtain ⟨c, hc, hr0⟩ := rpow_le_Cs B
  have hr : ∀ j, SpAux.Adm B j → ∀ X (V : Vel 3), bracket X ^ (-B.r) ≤
      c⁻¹ * (j.1.Cs j.2 X * (bracket X)⁻¹ * bracket (j.1.Vring j.2 X V) ^ 3) := fun j hj X V =>
    (hr0 j hj X).trans (mul_le_mul_of_nonneg_left (le_mul_of_one_le_right
      (mul_pos (j.1.Cs_pos j.2 X) (inv_pos.2 (bracket_pos X))).le (one_le_pow₀ (one_le_bracket _)))
      (inv_nonneg.2 hc.le))
  have ha := gX_adm Wt
  have hu := sym_CsInvUbar B Wt (b := gV) ha
  have hgu := IsSymbol.sum Finset.univ fun l (_ : l ∈ Finset.univ) =>
    ((gsym_gradCs B Wt ha l).mul (hu l)).congr_order
      (m' := fun _ X _ => bracket X ^ (-B.r)) fun _ _ _ _ => mul_one _
  have h0 := (((gsym_errorC B Wt ha).const_mul (-3)).add (gsym_div B Wt ha)).add
    (hgu.const_mul (3 / 2))
  have h2 := (((gsym_errorC B Wt ha).sub ((gsym_div B Wt ha).const_mul (1 / 3))).const_mul
    (5 / 3)).sub (hgu.const_mul (5 / 6))
  have h1 := fun v : Vel 3 => (((gsym_gradCs_clm B Wt ha (innerSL ℝ v)).const_mul (-13 / 2)).add
    ((gsym_errorU_clm B Wt ha (innerSL ℝ v)).const_mul (5 / 3))).sub
    ((IsSymbol.sum Finset.univ fun k (_ : k ∈ Finset.univ) => ((hu k).mul (gsym_dUbar_clm B Wt ha
      ((innerSL ℝ v).comp (ContinuousLinearMap.apply ℝ (Vel 3)
        (EuclideanSpace.single k (1 : ℝ)))))).congr_order fun _ _ _ _ => one_mul _).const_mul
      (5 / 6))
  choose μ0 μ2 v1 v3 T hT using fun j =>
    integral_ddPoly_mu ((polyGrowth_refPoly i).mul (polyGrowth_refPoly j))
  have hk := fun k : Fin 5 =>
    let H := ((h0.const_mul (μ0 k)).add (h1 (v1 k))).add (h2.const_mul (μ2 k))
    let H' := (H.add ((gsym_gradCs_clm B Wt ha (innerSL ℝ (v3 k))).const_mul (5 / 6))).add
      ((gsym_dUbar_clm B Wt ha (T k)).const_mul (5 / 6))
    (H'.mono (inv_nonneg.2 hc.le) hr).mul (gsym_refPoly B Wt k)
  have hdM := (scale_basic_to_gauss B Wt (sym_dM B Wt)).mono (inv_nonneg.2 hc.le)
    (m' := fun j X V => j.1.Cs j.2 X * (bracket X)⁻¹ *
        bracket (j.1.Vring j.2 X V) ^ 3) fun j hj X V =>
      (mul_le_mul_of_nonneg_right (hr0 j hj X) (pow_nonneg (bracket_pos _).le 3)).trans_eq (by ring)
  have hdd := ((hdM.const_mul 2).add (scale_basic_to_gauss B Wt (sym_dMtilde B Wt))).mul
    (gsym_refPoly B Wt i)
  refine ((hdd.sub (IsSymbol.sum Finset.univ fun k (_ : k ∈ Finset.univ) => hk k)).mul
    (gsym_sqrtM1 B Wt)).congr fun j _ X V => ?_
  rw [ddMicro_eq, ← dd_eq_ml, mul_comm]
  simp only [vr]
  congr 2
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 1
  rw [kapDD, hT k, ddc0, ddc1, ddc2, ddc3, ddc4]
  simp only [inner_add_left, inner_sub_left, real_inner_smul_left]
  rw [inner_clm_sum]
  simp only [map_smul, smul_eq_mul, innerSL_apply_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.apply_apply, PiLp.inner_apply, PiLp.smul_apply, RCLike.inner_apply,
    conj_trivial, Fin.sum_univ_three]
  ring

/-- `|D_{α,β} Ψᵢ| ≲ ⟨X⟩⁻¹ C̄_s ⟨V̊⟩^{5+|β|+2|α|} M₁^{1/2}`, uniformly. -/
theorem deriv_ddMicro_le (i : Fin 5) (α β : MI) : ∃ K : ℝ, ∀ B', B.Sibling B' → ∀ s, 0 ≤ s →
    ∀ X V, |B'.Dab Wt s α β (B'.ddMicro s i) X V| ≤
      K * (B'.Cs s X * (bracket X)⁻¹) * bracket (B'.Vring s X V) ^ (β.abs + 2 * α.abs + 5) *
        √(B'.M1 s X V) := by
  obtain ⟨C, -, h⟩ := (B.gsym_ddMicro Wt i).Dab_le α β
  exact ⟨C, fun B' hB' s hs X V => (h B' hB' s hs X V).trans_eq (by
    simp only [SymCalc.jv, SymCalc.vr]; ring)⟩

/-- If `fun u => F u * mu u` is integrable, then `fun V => F (B.Vring s X V) * B.M1 s X V` is
integrable. -/
theorem integrable_Vring_M1_ml (s : ℝ) (X : Vel 3) {F : Vel 3 → ℝ}
    (hF : Integrable fun u => F u * mu u) :
    Integrable fun V => F (B.Vring s X V) * B.M1 s X V := by
  have hC := B.Cs_pos s X
  have h1 : Integrable fun V : Vel 3 => F ((B.Cs s X)⁻¹ • V) * mu ((B.Cs s X)⁻¹ • V) :=
    hF.comp_smul (inv_ne_zero hC.ne')
  have h2 := (h1.comp_sub_right (B.Ubar X)).const_mul ((B.Cs s X)⁻¹ ^ 3)
  refine h2.congr (Filter.Eventually.of_forall fun V => ?_)
  simp only [B.M1_eq_mu, Vring]; ring

/-- `fun W => (2 * B.dM s X W + B.dMtilde s X W) * B.basis i s X W * B.basis j s X W` is
integrable. -/
theorem integrable_dd_basis_ml (s : ℝ) (X : Vel 3) (i j : Fin 5) :
    Integrable fun W => (2 * B.dM s X W + B.dMtilde s X W) * B.basis i s X W *
      B.basis j s X W := by
  set F : Vel 3 → ℝ := fun u =>
    ddPoly (B.ddc0 s X) (B.ddc1 s X) (B.ddc2 s X) (B.ddc3 s X) (B.ddc4 s X) u *
      (refPoly i u * refPoly j u) with hF
  have hFi : Integrable fun u => F u * mu u := by
    have h := ((polyGrowth_ddPoly (B.ddc0 s X) (B.ddc1 s X) (B.ddc2 s X) (B.ddc3 s X)
      (B.ddc4 s X)).mul ((polyGrowth_refPoly i).mul
        (polyGrowth_refPoly j))).integrable_maxwellian_mul
      (ρ := 1) (u := 0) (by norm_num : (0 : ℝ) < 3 / 5)
    refine h.congr (Filter.Eventually.of_forall fun u => ?_)
    simp only [hF, mu]; ring
  refine (B.integrable_Vring_M1_ml s X hFi).congr (Filter.Eventually.of_forall fun W => ?_)
  have hq := Real.mul_self_sqrt (B.M1_pos s X W).le
  simp only [hF, basis, B.dd_eq_ml]
  linear_combination (-(ddPoly (B.ddc0 s X) (B.ddc1 s X) (B.ddc2 s X) (B.ddc3 s X) (B.ddc4 s X)
    (B.Vring s X W) * refPoly i (B.Vring s X W) * refPoly j (B.Vring s X W))) * hq

/-- `P_m[(2d_M + d̃_M)F_M(W)] = Σᵢ cᵢ(W) Ψᵢ`. -/
theorem projMicro_dd_FM_eq (s : ℝ) (W : MacroField) (X V : Vel 3) :
    B.projMicro s (fun X V => (2 * B.dM s X V + B.dMtilde s X V) * B.FM s W X V) X V =
      ∑ i, FMAux.wc W i X * B.ddMicro s i X V := by
  have hf : ∀ Y U, (2 * B.dM s Y U + B.dMtilde s Y U) * B.FM s W Y U =
      ∑ i, FMAux.wc W i Y * ((2 * B.dM s Y U + B.dMtilde s Y U) * B.basis i s Y U) := by
    intro Y U
    rw [B.FM_eq_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by simp only [FMAux.wc]; ring
  have hp : ∀ j, pairV (fun U => (2 * B.dM s X U + B.dMtilde s X U) * B.FM s W X U)
      (B.basis j s X) = ∑ i, FMAux.wc W i X *
        pairV (fun U => (2 * B.dM s X U + B.dMtilde s X U) * B.basis i s X U) (B.basis j s X) := by
    intro j
    unfold pairV
    simp_rw [hf, Finset.sum_mul]
    rw [integral_finsetSum _ fun i _ => ((B.integrable_dd_basis_ml s X i j).const_mul
      (FMAux.wc W i X)).congr (Filter.Eventually.of_forall fun U => by simp only; ring)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun U => by simp only; ring)
  unfold projMicro projMacro
  simp only [hp]
  rw [hf]
  unfold ddMicro projMicro projMacro
  simp only [mul_sub, Finset.sum_sub_distrib, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  congr 1
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- If `t.length ≤ m`, then the absolute value of `Wt.φ X ^ t.length * PhaseCalc.dXL t u X` is
bounded above by `√(FMAux.En Wt m u X)`. -/
theorem abs_le_sqrt_En_ml {m : ℕ} (u : Vel 3 → ℝ) (X : Vel 3) {t : List (Fin 3)}
    (ht : t.length ≤ m) : |Wt.φ X ^ t.length * PhaseCalc.dXL t u X| ≤ √(FMAux.En Wt m u X) := by
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (FMAux.le_En Wt u X ht)

open PhaseCalc in
/-- **Pointwise bound for (6.8c)**: `|D_{α,β}P_m[(2d_M + d̃_M)F_M(W)]| ≲
⟨X⟩⁻¹C̄_s ⟨V̊⟩^{|β|+2|α|+5} M₁^{1/2} (Σᵢ E_{|α|}(cᵢ(W)))^{1/2}`. -/
theorem Dab_projMicro_dd_FM_le (α β : MI) : ∃ K : ℝ, 0 ≤ K ∧ ∀ B', B.Sibling B' → ∀ s, 0 ≤ s →
    ∀ W : MacroField, ContDiff ℝ ∞ W → ∀ X V,
      |B'.Dab Wt s α β (B'.projMicro s fun X V =>
          (2 * B'.dM s X V + B'.dMtilde s X V) * B'.FM s W X V) X V| ≤
        K * (B'.Cs s X * (bracket X)⁻¹) * bracket (B'.Vring s X V) ^ (β.abs + 2 * α.abs + 5) *
          √(B'.M1 s X V) * √(∑ i, FMAux.En Wt α.abs (FMAux.wc W i) X) := by
  choose Kψ hKψ using fun (i : Fin 5) (a : MI) => B.deriv_ddMicro_le Wt i a β
  set L := (partsNR (lX α)).length
  set Ks := ∑ i, ∑ p ∈ miPairs α.abs, |Kψ i p.1|
  have hKs0 : 0 ≤ Ks := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨(1 + L) * Ks, by positivity, fun B' hB' s hs W hW X V => ?_⟩
  set w := B'.Cs s X * (bracket X)⁻¹
  have hw : 0 ≤ w := (mul_pos (B'.Cs_pos s X) (inv_pos.2 (bracket_pos X))).le
  set J := bracket (B'.Vring s X V)
  have hJ1 : 1 ≤ J := one_le_bracket _
  set M := √(B'.M1 s X V)
  have hM : 0 ≤ M := Real.sqrt_nonneg _
  set E := ∑ i, FMAux.En Wt α.abs (FMAux.wc W i) X
  have hE : ∀ i, √(FMAux.En Wt α.abs (FMAux.wc W i) X) ≤ √E := fun i =>
    Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun i => FMAux.En Wt α.abs (FMAux.wc W i) X)
      (fun i _ => FMAux.En_nonneg _ _ _ _) (Finset.mem_univ i))
  -- the bound for `D_{a,β}Ψᵢ`, `|a| ≤ |α|`
  have hψ : ∀ i (a : MI), a.abs ≤ α.abs →
      |B'.Dab Wt s a β (B'.ddMicro s i) X V| ≤ (∑ p ∈ miPairs α.abs, |Kψ i p.1|) * w *
        J ^ (β.abs + 2 * α.abs + 5) * M := by
    intro i a ha
    refine (hKψ i a B' hB' s hs X V).trans ?_
    have h1 : |Kψ i a| ≤ ∑ p ∈ miPairs α.abs, |Kψ i p.1| :=
      Finset.single_le_sum (f := fun p : MI × MI => |Kψ i p.1|) (fun _ _ => abs_nonneg _)
        (mem_miPairs_iff_ml.2 (by simp [FMAux.miabs_zero]; exact ha) : (a, (0 : MI)) ∈ _)
    have h2 : J ^ (β.abs + 2 * a.abs + 5) ≤ J ^ (β.abs + 2 * α.abs + 5) :=
      pow_le_pow_right₀ hJ1 (by omega)
    calc Kψ i a * w * J ^ (β.abs + 2 * a.abs + 5) * M
        ≤ |Kψ i a| * w * J ^ (β.abs + 2 * α.abs + 5) * M := by
          gcongr
          · exact le_abs_self _
        _ ≤ _ := by gcongr
  have e := funext fun X => funext fun V => B'.projMicro_dd_FM_eq s W X V
  rw [e]
  show |B'.Dab Wt s α β (fun X V => ∑ i, mulX (FMAux.wc W i) (B'.ddMicro s i) X V) X V| ≤ _
  rw [FMAux.Dab_finsum B' Wt s Finset.univ
    (fun i => (B'.sm_ddMicro s i).mulX (FMAux.contDiff_wc hW i)) α β X V]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hterm : ∀ i, |B'.Dab Wt s α β (mulX (FMAux.wc W i) (B'.ddMicro s i)) X V| ≤
      (1 + L) * (∑ p ∈ miPairs α.abs, |Kψ i p.1|) * w * J ^ (β.abs + 2 * α.abs + 5) * M * √E := by
    intro i
    rw [FMAux.Dab_mulX_eq B' Wt s (FMAux.contDiff_wc hW i) (B'.sm_ddMicro s i)]
    set Kq := (∑ p ∈ miPairs α.abs, |Kψ i p.1|) * w * J ^ (β.abs + 2 * α.abs + 5) * M
    have hKq : 0 ≤ Kq := by positivity
    refine (abs_add_le _ _).trans ?_
    have h0 : |Wt.φ X ^ α.abs * dXL (lX α) (FMAux.wc W i) X * B'.Dab Wt s 0 β (B'.ddMicro s i) X V|
        ≤ √E * Kq := by
      rw [abs_mul]
      have h := abs_le_sqrt_En_ml Wt (FMAux.wc W i) X (t := lX α) (m := α.abs)
        (by rw [length_lX])
      rw [length_lX] at h
      exact mul_le_mul (h.trans (hE i)) (hψ i 0 (by simp [FMAux.miabs_zero])) (abs_nonneg _)
        (Real.sqrt_nonneg _)
    have hj : ∀ j : Fin L, |Wt.φ X ^ ((partsNR (lX α))[j.1]).1.length *
        dXL ((partsNR (lX α))[j.1]).1 (FMAux.wc W i) X *
        B'.Dab Wt s (cnt ((partsNR (lX α))[j.1]).2) β (B'.ddMicro s i) X V| ≤ √E * Kq := by
      intro j
      obtain ⟨-, h2, h3⟩ := partsNR_spec (lX α) _ (List.getElem_mem j.2)
      rw [length_lX] at h3
      have ha : (cnt ((partsNR (lX α))[j.1]).2).abs ≤ α.abs := by
        have := congrArg MI.abs h2
        rw [miabs_add, cnt_lX] at this
        omega
      rw [abs_mul]
      exact mul_le_mul ((abs_le_sqrt_En_ml Wt (FMAux.wc W i) X h3.le).trans (hE i))
        (hψ i _ ha) (abs_nonneg _) (Real.sqrt_nonneg _)
    calc _ ≤ √E * Kq + ∑ j : Fin L, √E * Kq :=
          add_le_add h0 ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => hj j))
      _ = _ := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  calc ∑ i, |B'.Dab Wt s α β (mulX (FMAux.wc W i) (B'.ddMicro s i)) X V|
      ≤ ∑ i, (1 + L) * (∑ p ∈ miPairs α.abs, |Kψ i p.1|) * w * J ^ (β.abs + 2 * α.abs + 5) * M *
          √E := Finset.sum_le_sum fun i _ => hterm i
    _ = _ := by simp only [Ks, ← Finset.sum_mul, ← Finset.mul_sum]

/-- The `Λ`-weighted square integral of the bound of `Dab_projMicro_dd_FM_le` is controlled by the
`Y_η` norms of `D^{≤|α|}F_M` (Lemma 6.1 (6.1b), Lemma C.13 lower bound `FMAux.TL`). -/
theorem lintegral_dd_bound_le (hQ : TransportAdmissible Q B.r) (α β : MI) (η : ℝ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ B', B.Sibling B' → ∀ s, 0 ≤ s → ∀ W : MacroField, ContDiff ℝ ∞ W →
      ∀ K : ℝ, ∫⁻ X, ENNReal.ofReal (bracket X ^ η) * ∫⁻ V, ENNReal.ofReal
        ((K * (B'.Cs s X * (bracket X)⁻¹) * bracket (B'.Vring s X V) ^ (β.abs + 2 * α.abs + 5) *
          √(B'.M1 s X V) * √(∑ i, FMAux.En Wt α.abs (FMAux.wc W i) X)) ^ 2 / B'.Lam Q s X V) ≤
        ENNReal.ofReal (A * K ^ 2) *
          ∑ p ∈ miPairs α.abs, YNormSq η (B'.Dab Wt s p.1 p.2 (B'.FM s W)) := by
  obtain ⟨CL, hCL⟩ := B.lam_interp_linear Q hQ
  obtain ⟨KT, hKT0, hKT⟩ := FMAux.TL B Wt α.abs
  set N := β.abs + 2 * α.abs + 5
  set Iμ := ∫⁻ w : Vel 3, ENNReal.ofReal (bracket w ^ (2 * N) * mu w) with hIμ
  have hIμ_lt : Iμ < ⊤ := FMAux.lintegral_bracket_pow_mu_lt_top N
  set Nc : ℝ := ∑ j ∈ Finset.range (α.abs + 1), (3 : ℝ) ^ j
  have hNc : 0 ≤ Nc := Finset.sum_nonneg fun _ _ => by positivity
  refine ⟨CL ^ 2 * Iμ.toReal * Nc * KT, by positivity, fun B' hB' s hs W hW K => ?_⟩
  set S : Vel 3 → ℝ≥0∞ := fun X => ∑ p ∈ miPairs α.abs,
    ∫⁻ V, ENNReal.ofReal (B'.Dab Wt s p.1 p.2 (B'.FM s W) X V ^ 2) with hS
  -- the coefficients
  have hE : ∀ X, ENNReal.ofReal (∑ i, FMAux.En Wt α.abs (FMAux.wc W i) X) ≤
      ENNReal.ofReal (Nc * KT) * S X := by
    intro X
    have e : ∑ i, FMAux.En Wt α.abs (FMAux.wc W i) X = ∑ j ∈ Finset.range (α.abs + 1),
        ∑ r : Fin j → Fin 3, ∑ i, (Wt.φ X ^ (List.ofFn r).length *
          PhaseCalc.dXL (List.ofFn r) (FMAux.wc W i) X) ^ 2 := by
      unfold FMAux.En
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_comm]
      simp only [List.length_ofFn]
    rw [e, ENNReal.ofReal_sum_of_nonneg fun j _ => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => sq_nonneg _]
    have h1 : ∀ j ∈ Finset.range (α.abs + 1), ENNReal.ofReal (∑ r : Fin j → Fin 3, ∑ i,
        (Wt.φ X ^ (List.ofFn r).length * PhaseCalc.dXL (List.ofFn r) (FMAux.wc W i) X) ^ 2) ≤
        ENNReal.ofReal ((3 : ℝ) ^ j) * (ENNReal.ofReal KT * S X) := by
      intro j hj
      rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _]
      calc ∑ r : Fin j → Fin 3, ENNReal.ofReal (∑ i, (Wt.φ X ^ (List.ofFn r).length *
            PhaseCalc.dXL (List.ofFn r) (FMAux.wc W i) X) ^ 2)
          ≤ ∑ _r : Fin j → Fin 3, ENNReal.ofReal KT * S X := by
            refine Finset.sum_le_sum fun r _ => ?_
            refine hKT B' hB' s hs W hW X (List.ofFn r) ?_
            rw [List.length_ofFn]; exact Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
        _ = _ := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
              nsmul_eq_mul]
            congr 1
            rw [← ENNReal.ofReal_natCast]; push_cast; rfl
    refine (Finset.sum_le_sum h1).trans (le_of_eq ?_)
    rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity,
      ← mul_assoc, ← ENNReal.ofReal_mul hNc]
  -- pointwise in `(X, V)`
  have hpt : ∀ (X : Vel 3) V, ENNReal.ofReal ((K * (B'.Cs s X * (bracket X)⁻¹) *
      bracket (B'.Vring s X V) ^ N *
      √(B'.M1 s X V) * √(∑ i, FMAux.En Wt α.abs (FMAux.wc W i) X)) ^ 2 / B'.Lam Q s X V) ≤
      ENNReal.ofReal (K ^ 2 * CL ^ 2 * ∑ i, FMAux.En Wt α.abs (FMAux.wc W i) X) *
        ENNReal.ofReal (bracket (B'.Vring s X V) ^ (2 * N) * mu (B'.Vring s X V) *
          (B'.Cs s X)⁻¹ ^ 3) := by
    intro X V
    have hL := B'.Lam_pos_pt Q s X V
    have hE0 : 0 ≤ ∑ i, FMAux.En Wt α.abs (FMAux.wc W i) X :=
      Finset.sum_nonneg fun _ _ => FMAux.En_nonneg _ _ _ _
    have hC := B'.Cs_pos s X
    have hJX := bracket_pos X
    have hJ1 : 1 ≤ bracket (B'.Vring s X V) := one_le_bracket _
    have hlam : (B'.Cs s X * (bracket X)⁻¹) ^ 2 ≤ CL ^ 2 * B'.Lam Q s X V := by
      have h := hCL B' hB' s hs X V
      rw [Real.rpow_neg_one] at h
      have h1 : B'.Cs s X * (bracket X)⁻¹ ≤ (bracket X)⁻¹ * (1 + ‖V‖ + B'.Cs s X *
          bracket (B'.Vring s X V)) := by
        rw [mul_comm]
        gcongr
        nlinarith [norm_nonneg V]
      have h2 := h1.trans h
      have h3 : 0 ≤ B'.Cs s X * (bracket X)⁻¹ := by positivity
      calc (B'.Cs s X * (bracket X)⁻¹) ^ 2 ≤ (CL * B'.Lam Q s X V ^ (1 / 2 : ℝ)) ^ 2 :=
            pow_le_pow_left₀ h3 h2 2
        _ = CL ^ 2 * B'.Lam Q s X V := by
            rw [mul_pow, ← Real.sqrt_eq_rpow, Real.sq_sqrt hL.le]
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [div_le_iff₀ hL]
    have hM : B'.M1 s X V = (B'.Cs s X)⁻¹ ^ 3 * mu (B'.Vring s X V) := B'.M1_eq_mu s X V
    have hsq1 : √(B'.M1 s X V) ^ 2 = B'.M1 s X V := Real.sq_sqrt (B'.M1_pos s X V).le
    have hsq2 : √(∑ i, FMAux.En Wt α.abs (FMAux.wc W i) X) ^ 2 =
        ∑ i, FMAux.En Wt α.abs (FMAux.wc W i) X := Real.sq_sqrt hE0
    have hmu : 0 ≤ mu (B'.Vring s X V) := by unfold mu maxwellian; positivity
    calc (K * (B'.Cs s X * (bracket X)⁻¹) * bracket (B'.Vring s X V) ^ N * √(B'.M1 s X V) *
          √(∑ i, FMAux.En Wt α.abs (FMAux.wc W i) X)) ^ 2
        = (B'.Cs s X * (bracket X)⁻¹) ^ 2 * (K ^ 2 * (∑ i, FMAux.En Wt α.abs (FMAux.wc W i) X) *
          (bracket (B'.Vring s X V) ^ (2 * N) * mu (B'.Vring s X V) * (B'.Cs s X)⁻¹ ^ 3)) := by
          rw [mul_pow, mul_pow, mul_pow, mul_pow, hsq1, hsq2, hM, ← pow_mul, mul_comm N 2]; ring
      _ ≤ CL ^ 2 * B'.Lam Q s X V * (K ^ 2 * (∑ i, FMAux.En Wt α.abs (FMAux.wc W i) X) *
          (bracket (B'.Vring s X V) ^ (2 * N) * mu (B'.Vring s X V) * (B'.Cs s X)⁻¹ ^ 3)) :=
          mul_le_mul_of_nonneg_right hlam (by positivity)
      _ = _ := by ring
  -- the `V`-integral
  have hV : ∀ X, ∫⁻ V, ENNReal.ofReal (bracket (B'.Vring s X V) ^ (2 * N) * mu (B'.Vring s X V) *
      (B'.Cs s X)⁻¹ ^ 3) = Iμ := by
    intro X
    show _ = ∫⁻ w : Vel 3, ENNReal.ofReal (bracket w ^ (2 * N) * mu w)
    rw [← FMAux.lintegral_Vring_sqrtM1 B' s X N]
    refine lintegral_congr fun V => ?_
    rw [mul_pow, Real.sq_sqrt (B'.M1_pos s X V).le, B'.M1_eq_mu, ← pow_mul, mul_comm N 2]
    ring_nf
  have hmeas : ∀ p : MI × MI, Measurable fun X => ENNReal.ofReal (bracket X ^ η) *
      ∫⁻ V, ENNReal.ofReal (B'.Dab Wt s p.1 p.2 (B'.FM s W) X V ^ 2) := fun p =>
    (measurable_ofReal_bracket η).mul (measurable_ofReal_sq
      (SpAux.continuous_Dab B' Wt s p.1 p.2 (FMAux.sm_FM B' s hW))).lintegral_prod_right'
  calc ∫⁻ X, ENNReal.ofReal (bracket X ^ η) * ∫⁻ V, ENNReal.ofReal
        ((K * (B'.Cs s X * (bracket X)⁻¹) * bracket (B'.Vring s X V) ^ N *
          √(B'.M1 s X V) * √(∑ i, FMAux.En Wt α.abs (FMAux.wc W i) X)) ^ 2 / B'.Lam Q s X V)
      ≤ ∫⁻ X, ENNReal.ofReal (bracket X ^ η) * (ENNReal.ofReal (K ^ 2 * CL ^ 2) *
          ENNReal.ofReal (∑ i, FMAux.En Wt α.abs (FMAux.wc W i) X) * Iμ) := by
        refine lintegral_mono fun X => ?_
        gcongr
        refine (lintegral_mono fun V => hpt X V).trans (le_of_eq ?_)
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hV, ENNReal.ofReal_mul (by positivity)]
    _ ≤ ∫⁻ X, ENNReal.ofReal (K ^ 2 * CL ^ 2) * Iμ * ENNReal.ofReal (Nc * KT) *
          (ENNReal.ofReal (bracket X ^ η) * S X) := by
        refine lintegral_mono fun X => ?_
        calc ENNReal.ofReal (bracket X ^ η) * (ENNReal.ofReal (K ^ 2 * CL ^ 2) *
              ENNReal.ofReal (∑ i, FMAux.En Wt α.abs (FMAux.wc W i) X) * Iμ)
            ≤ ENNReal.ofReal (bracket X ^ η) * (ENNReal.ofReal (K ^ 2 * CL ^ 2) *
              (ENNReal.ofReal (Nc * KT) * S X) * Iμ) := by gcongr; exact hE X
          _ = _ := by ring
    _ = ENNReal.ofReal (K ^ 2 * CL ^ 2) * Iμ * ENNReal.ofReal (Nc * KT) *
          ∑ p ∈ miPairs α.abs, YNormSq η (B'.Dab Wt s p.1 p.2 (B'.FM s W)) := by
        rw [lintegral_const_mul' _ _ (by
          exact ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hIμ_lt.ne)
            ENNReal.ofReal_ne_top)]
        congr 1
        simp only [hS, Finset.mul_sum]
        rw [lintegral_finsetSum' _ fun p _ => (hmeas p).aemeasurable]
        rfl
    _ = _ := by
        congr 1
        rw [← ENNReal.ofReal_toReal hIμ_lt.ne, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        rw [ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
        ring

/-- **The `(α, β)` term of (6.8c)** (BCGJVY §6.5, proof of (6.8c)): by (C.14), (C.16) and (C.32b),
`‖D_{α,β}P_m[(2d_M + d̃_M)F_M]‖_{L²_V} ≲ ⟨X⟩⁻¹C̄_s ‖D^{⪯(α,0)}F_M‖_{L²_V}`, and
`⟨X⟩⁻¹C̄_s ≲ Λ^{1/2}` (6.1b); integrating in `X` against `⟨X⟩^η D_{α,β}g` gives
`|⟨D_{α,β}P_m[(2d_M + d̃_M)F_M], D_{α,β}g⟩_{Y_η}| ≲ ‖D^{≤|α|+|β|}F_M‖_{Y_η}‖D_{α,β}g‖_{Y_{Λ,η}}`. -/
theorem macro_dM_term_le (hQ : TransportAdmissible Q B.r) (α β : MI) (η : ℝ) :
    ∃ C : ℝ, ∀ B', B.Sibling B' → ∀ s, 0 ≤ s → ∀ W, IsMacroRegular η W → ∀ g,
      IsPhaseRegular η g →
      |∫ X, bracket X ^ η * ∫ V, B'.Dab Wt s α β (B'.projMicro s fun X V =>
          (2 * B'.dM s X V + B'.dMtilde s X V) * B'.FM s W X V) X V * B'.Dab Wt s α β g X V| ≤
        C * √(∑ q ∈ miPairs (α.abs + β.abs),
          (YNormSq η (B'.Dab Wt s q.1 q.2 (B'.FM s W))).toReal) *
          √(B'.YLamNormSq Q s η (B'.Dab Wt s α β g)).toReal := by
  obtain ⟨Cp, hCp, hpair⟩ := abs_pairing_le_lam Q
  obtain ⟨K, hK0, hK⟩ := B.Dab_projMicro_dd_FM_le Wt α β
  obtain ⟨A, hA0, hA⟩ := B.lintegral_dd_bound_le Q Wt hQ α β η
  refine ⟨√(A * K ^ 2) * √Cp, fun B' hB' s hs W hW g hg => ?_⟩
  set N := β.abs + 2 * α.abs + 5
  set G : PhaseFn := fun X V => K * (B'.Cs s X * (bracket X)⁻¹) * bracket (B'.Vring s X V) ^ N *
    √(B'.M1 s X V) * √(∑ i, FMAux.En Wt α.abs (FMAux.wc W i) X) with hGdef
  have hGc : Continuous fun p : Vel 3 × Vel 3 => G p.1 p.2 := by
    have hC : Continuous fun p : Vel 3 × Vel 3 => B'.Cs s p.1 :=
      (B'.continuous_Cs_ml s).comp continuous_fst
    have hJ : Continuous fun p : Vel 3 × Vel 3 => bracket p.1 :=
        continuous_bracket.comp continuous_fst
    have hV : Continuous fun p : Vel 3 × Vel 3 => B'.Vring s p.1 p.2 :=
      (SpAux.contDiff_Vring B' s).continuous
    have hM : Continuous fun p : Vel 3 × Vel 3 => B'.M1 s p.1 p.2 := B'.continuous_M1_ml s
    have hE : Continuous fun p : Vel 3 × Vel 3 => ∑ i, FMAux.En Wt α.abs (FMAux.wc W i) p.1 :=
      continuous_finsetSum _ fun i _ =>
        (FMAux.continuous_En Wt α.abs (FMAux.contDiff_wc hW.1 i)).comp continuous_fst
    have hJ0 : ∀ p : Vel 3 × Vel 3, bracket p.1 ≠ 0 := fun p => (bracket_pos p.1).ne'
    simp only [hGdef]
    exact ((((continuous_const.mul (hC.mul (hJ.inv₀ hJ0))).mul
      ((continuous_bracket.comp hV).pow N)).mul hM.sqrt).mul hE.sqrt)
  have hfG : ∀ X V, |B'.Dab Wt s α β (B'.projMicro s fun X V =>
      (2 * B'.dM s X V + B'.dMtilde s X V) * B'.FM s W X V) X V| ≤ G X V :=
    hK B' hB' s hs W hW.1
  have key := hpair B' s η _ G _ (B'.isPhaseRegular_Dab Wt hg hs α β) hGc hfG
  have h1 := hA B' hB' s hs W hW.1 K
  set Yq : MI × MI → ℝ≥0∞ := fun q => YNormSq η (B'.Dab Wt s q.1 q.2 (B'.FM s W))
  have hYq : ∀ q, Yq q < ⊤ := fun q => B'.YNormSq_Dab_FM_lt_top Wt hW hs q.1 q.2
  have hsub : ∑ p ∈ miPairs α.abs, Yq p ≤ ∑ q ∈ miPairs (α.abs + β.abs), Yq q :=
    Finset.sum_le_sum_of_subset (fun p hp => mem_miPairs_iff_ml.2
      ((mem_miPairs_iff_ml.1 hp).trans (by omega)))
  set YL := B'.YLamNormSq Q s η (B'.Dab Wt s α β g)
  have hYL : YL < ⊤ := B'.YLamNormSq_lt_top_ml Q (B'.isPhaseRegular_Dab Wt hg hs α β) hs
  set Sr := ∑ q ∈ miPairs (α.abs + β.abs), (Yq q).toReal
  have hSr : ∑ q ∈ miPairs (α.abs + β.abs), Yq q = ENNReal.ofReal Sr := by
    rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => ENNReal.toReal_nonneg]
    exact Finset.sum_congr rfl fun q _ => (ENNReal.ofReal_toReal (hYq q).ne).symm
  have hS0 : 0 ≤ Sr := Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
  have key2 : ENNReal.ofReal |∫ X, bracket X ^ η * ∫ V, B'.Dab Wt s α β (B'.projMicro s fun X V =>
      (2 * B'.dM s X V + B'.dMtilde s X V) * B'.FM s W X V) X V * B'.Dab Wt s α β g X V| ≤
      ENNReal.ofReal (√(A * K ^ 2 * Sr) * √(Cp * YL.toReal)) := by
    refine key.trans ?_
    rw [ENNReal.ofReal_mul (Real.sqrt_nonneg _), Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
      ← ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
      ← ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul hCp.le,
      ENNReal.ofReal_toReal hYL.ne, ← hSr]
    gcongr
    exact h1.trans (by gcongr)
  rw [ENNReal.ofReal_le_ofReal_iff (by positivity)] at key2
  refine key2.trans (le_of_eq ?_)
  rw [Real.sqrt_mul (by positivity), Real.sqrt_mul hCp.le]
  ring

/-- **BCGJVY Theorem 6.3, (6.8c)**: `⟨P_m[(2d_M + d̃_M) F̃_M], F̃_m⟩_{Y^k_η} ≲
‖F̃_m‖_{Y^k_{Λ,η}} ‖F̃_M‖_{Y^k_η}`. -/
theorem macro_dM_estimate (hQ : TransportAdmissible Q B.r) (k : ℕ) (η ν : ℝ) (hν : 0 < ν)
    (hν1 : ν ≤ 1) :
    ∃ C : ℝ, ∀ B', B.Sibling B' → ∀ s, 0 ≤ s → ∀ W, IsMacroRegular η W → ∀ g, IsPhaseRegular η g →
      B'.projMicro s g = g →
      B'.YkInner Wt s ν k η (B'.projMicro s fun X V =>
          (2 * B'.dM s X V + B'.dMtilde s X V) * B'.FM s W X V) g ≤
        C * B'.YkLamNorm Q Wt s ν k η g * B'.YkNorm Wt s ν k η (B'.FM s W) := by
  have hterm := fun p : MI × MI => B.macro_dM_term_le Q Wt hQ p.1 p.2 η
  choose Cp hCp using hterm
  set Kt := ∑ p ∈ miPairs k, |Cp p|
  refine ⟨Kt * √(k.factorial : ℝ) * √((miPairs k).card : ℝ),
    fun B' hB s hs W hW g hg _ => ?_⟩
  set f : PhaseFn := B'.projMicro s fun X V => (2 * B'.dM s X V + B'.dMtilde s X V) * B'.FM s W X V
  set n : MI × MI → ℝ := fun q : MI × MI => (YNormSq η (B'.Dab Wt s q.1 q.2 (B'.FM s W))).toReal
  set l : MI × MI → ℝ := fun p : MI × MI =>
    (B'.YLamNormSq Q s η (B'.Dab Wt s p.1 p.2 g)).toReal
  set c : MI × MI → ℝ := fun p : MI × MI => yCoeff ν k p.1 p.2
  have hc : ∀ p : MI × MI, 0 ≤ c p := fun p => yCoeff_nonneg_ml hν k p.1 p.2
  have hn : ∀ q : MI × MI, 0 ≤ n q := fun q => ENNReal.toReal_nonneg
  have hl : ∀ p : MI × MI, 0 ≤ l p := fun p => ENNReal.toReal_nonneg
  have hlfin : ∀ p : MI × MI, B'.YLamNormSq Q s η (B'.Dab Wt s p.1 p.2 g) < ⊤ := fun p =>
    B'.YLamNormSq_lt_top_ml Q (B'.isPhaseRegular_Dab Wt hg hs p.1 p.2) hs
  have hN2 : B'.YkNorm Wt s ν k η (B'.FM s W) ^ 2 = ∑ q ∈ miPairs k, c q * n q := by
    rw [YkNorm, Real.sq_sqrt ENNReal.toReal_nonneg, YkNormSq, ENNReal.toReal_sum fun q _ =>
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (B'.YNormSq_Dab_FM_lt_top Wt hW hs _ _).ne]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hc q)]
  have hL2 : B'.YkLamNorm Q Wt s ν k η g ^ 2 = ∑ p ∈ miPairs k, c p * l p := by
    rw [YkLamNorm, Real.sq_sqrt ENNReal.toReal_nonneg, YkLamNormSq, ENNReal.toReal_sum fun p _ =>
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hlfin p).ne]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hc p)]
  set N := B'.YkNorm Wt s ν k η (B'.FM s W)
  set L := B'.YkLamNorm Q Wt s ν k η g
  have hN : 0 ≤ N := B'.YkNorm_nonneg_ml Wt _ _ _ _ _
  have hL : 0 ≤ L := B'.YkLamNorm_nonneg_ml Q Wt _ _ _ _ _
  -- the `(α, β)` terms
  have hterm : ∀ p ∈ miPairs k, c p * |∫ X, bracket X ^ η * ∫ V, B'.Dab Wt s p.1 p.2 f X V *
      B'.Dab Wt s p.1 p.2 g X V| ≤ Kt * (√(k.factorial : ℝ) * N) * √(c p * l p) := by
    intro p hp
    have h1 := hCp p B' hB s hs W hW g hg
    have hsub : c p * ∑ q ∈ miPairs (p.1.abs + p.2.abs), n q ≤ k.factorial * N ^ 2 := by
      rw [hN2, Finset.mul_sum, Finset.mul_sum]
      calc ∑ q ∈ miPairs (p.1.abs + p.2.abs), c p * n q
          ≤ ∑ q ∈ miPairs (p.1.abs + p.2.abs), (k.factorial : ℝ) * (c q * n q) :=
            Finset.sum_le_sum fun q hq => by
              rw [← mul_assoc]
              exact mul_le_mul_of_nonneg_right (yCoeff_le_of_le hν hν1 hp
                (mem_miPairs_iff_ml.1 hq)) (hn q)
        _ ≤ ∑ q ∈ miPairs k, (k.factorial : ℝ) * (c q * n q) :=
            Finset.sum_le_sum_of_subset_of_nonneg (fun q hq => mem_miPairs_iff_ml.2
              ((mem_miPairs_iff_ml.1 hq).trans (mem_miPairs_iff_ml.1 hp)))
              fun q _ _ => mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (hc q) (hn q))
    have hCK : |Cp p| ≤ Kt := Finset.single_le_sum (fun q _ => abs_nonneg (Cp q)) hp
    calc c p * |∫ X, bracket X ^ η * ∫ V, B'.Dab Wt s p.1 p.2 f X V * B'.Dab Wt s p.1 p.2 g X V|
        ≤ c p * (Cp p * √(∑ q ∈ miPairs (p.1.abs + p.2.abs), n q) * √(l p)) :=
          mul_le_mul_of_nonneg_left h1 (hc p)
      _ ≤ c p * (|Cp p| * √(∑ q ∈ miPairs (p.1.abs + p.2.abs), n q) * √(l p)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (le_abs_self _) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)) (hc p)
      _ = |Cp p| * √(c p * ∑ q ∈ miPairs (p.1.abs + p.2.abs), n q) * √(c p * l p) := by
          rw [Real.sqrt_mul (hc p), Real.sqrt_mul (hc p)]
          have := Real.mul_self_sqrt (hc p)
          linear_combination (|Cp p| * √(∑ q ∈ miPairs (p.1.abs + p.2.abs), n q) * √(l p)) *
            this.symm
      _ ≤ Kt * √((k.factorial : ℝ) * N ^ 2) * √(c p * l p) := by
          gcongr
      _ = Kt * (√(k.factorial : ℝ) * N) * √(c p * l p) := by
          rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq hN]
  have hCS : ∑ p ∈ miPairs k, √(c p * l p) ≤ √((miPairs k).card : ℝ) * L := by
    have := Finset.sum_mul_sq_le_sq_mul_sq (miPairs k) (fun _ => (1 : ℝ))
      (fun p => √(c p * l p))
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one,
      Real.sq_sqrt (mul_nonneg (hc _) (hl _))] at this
    rw [← hL2] at this
    have h0 : 0 ≤ ∑ p ∈ miPairs k, √(c p * l p) :=
      Finset.sum_nonneg fun p _ => Real.sqrt_nonneg _
    rw [← Real.sqrt_sq hL, ← Real.sqrt_mul (Nat.cast_nonneg _)]
    exact Real.le_sqrt_of_sq_le this
  refine (le_abs_self _).trans ?_
  unfold YkInner
  calc |∑ p ∈ miPairs k, yCoeff ν k p.1 p.2 * ∫ X, bracket X ^ η * ∫ V,
        B'.Dab Wt s p.1 p.2 f X V * B'.Dab Wt s p.1 p.2 g X V|
      ≤ ∑ p ∈ miPairs k, c p * |∫ X, bracket X ^ η * ∫ V,
          B'.Dab Wt s p.1 p.2 f X V * B'.Dab Wt s p.1 p.2 g X V| := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq (Finset.sum_congr rfl fun p _ => ?_))
        rw [abs_mul, abs_of_nonneg (hc p)]
    _ ≤ ∑ p ∈ miPairs k, Kt * (√(k.factorial : ℝ) * N) * √(c p * l p) :=
        Finset.sum_le_sum hterm
    _ = Kt * (√(k.factorial : ℝ) * N) * ∑ p ∈ miPairs k, √(c p * l p) := by
        rw [Finset.mul_sum]
    _ ≤ Kt * (√(k.factorial : ℝ) * N) * (√((miPairs k).card : ℝ) * L) := by
        have : 0 ≤ Kt := Finset.sum_nonneg fun q _ => abs_nonneg (Cp q)
        gcongr
    _ = Kt * √(k.factorial : ℝ) * √((miPairs k).card : ℝ) * L * N := by ring

/-- `c_p ≤ k! ν⁻¹ c_q` when `|q| ≤ |p| + 1` (one extra derivative costs `ν⁻¹`). -/
theorem yCoeff_le_of_le_succ {ν : ℝ} (hν : 0 < ν) (hν1 : ν ≤ 1) {k : ℕ} {p q : MI × MI}
    (hp : p ∈ miPairs k) (hq : q.1.abs + q.2.abs ≤ p.1.abs + p.2.abs + 1) :
    yCoeff ν k p.1 p.2 ≤ k.factorial * ν⁻¹ * yCoeff ν k q.1 q.2 := by
  have hpk := mem_miPairs_iff_ml.1 hp
  unfold yCoeff
  have hz : ν ^ ((p.1.abs + p.2.abs : ℤ) - k) ≤ ν⁻¹ * ν ^ ((q.1.abs + q.2.abs : ℤ) - k) := by
    rw [← zpow_neg_one, ← zpow_add₀ hν.ne']
    exact zpow_le_zpow_right_of_le_one₀ hν hν1 (by omega)
  have hz0 : 0 ≤ ν⁻¹ * ν ^ ((q.1.abs + q.2.abs : ℤ) - k) :=
    mul_nonneg (inv_nonneg.2 hν.le) (zpow_nonneg hν.le _)
  have hf1 : ((p.1.abs.factorial : ℝ) / p.1.fact) ≤ k.factorial := by
    have h1 : (1 : ℝ) ≤ p.1.fact := by
      exact_mod_cast Nat.one_le_iff_ne_zero.2 (by
        unfold MI.fact; exact Finset.prod_ne_zero_iff.2 fun i _ => Nat.factorial_ne_zero _)
    rw [div_le_iff₀ (by linarith)]
    have : (p.1.abs.factorial : ℝ) ≤ k.factorial := by
      exact_mod_cast Nat.factorial_le (by omega)
    nlinarith [Nat.cast_nonneg (α := ℝ) k.factorial]
  have hf2 : (1 : ℝ) ≤ (q.1.abs.factorial : ℝ) / q.1.fact := by
    have hpos : (0 : ℝ) < q.1.fact := by
      exact_mod_cast Nat.pos_of_ne_zero (by
        unfold MI.fact; exact Finset.prod_ne_zero_iff.2 fun i _ => Nat.factorial_ne_zero _)
    rw [le_div_iff₀ hpos, one_mul]
    exact_mod_cast MI.fact_le_factorial_abs q.1
  have hf0 : 0 ≤ ((p.1.abs.factorial : ℝ) / p.1.fact) :=
    div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  calc ν ^ ((p.1.abs + p.2.abs : ℤ) - k) * ((p.1.abs.factorial : ℝ) / p.1.fact)
      ≤ ν⁻¹ * ν ^ ((q.1.abs + q.2.abs : ℤ) - k) * k.factorial := mul_le_mul hz hf1 hf0 hz0
    _ ≤ ν⁻¹ * ν ^ ((q.1.abs + q.2.abs : ℤ) - k) * k.factorial *
          ((q.1.abs.factorial : ℝ) / q.1.fact) := by
        nlinarith [mul_nonneg hz0 (Nat.cast_nonneg (α := ℝ) k.factorial)]
    _ = _ := by ring

/-- **The `(α, β)` term of (6.8d)** (BCGJVY §6.5, proof of (6.8d)): with the commutator
`h₂ = h₂,₁ + P_m[h₂,₂]` (as `h₄` in Corollary 6.9, (C.9), (C.12), (C.32b), `C̄_s ≲ 1`) and, for
`|α| < k`, `‖V·∇_X D_{α,β}F_M‖_{L²_V} ≲ ⟨X⟩⁻¹C̄_s Σᵢ‖D^{⪯(α+eᵢ,0)}F_M‖_{L²_V}` ((C.3), (C.32b)):
the `(α, β)` term of `⟨P_m[V·∇_X F_M], g⟩_{Y^k_η}`, minus its top-order cross part when `|α| = k`,
is `≲ ‖D^{≤ min(|α|+|β|+1, k)}F_M‖_{Y_η} ‖D^{≤|α|+|β|}g‖_{Y_{Λ,η}}`.

**Statement widened (user decision 2026-11-17).** The `g`-factor was `‖D_{α,β} g‖_{Y_{Λ,η}}`; it is
now `(Σ_{q ∈ miPairs(|α|+|β|)} ‖D_q g‖²_{Y_{Λ,η}})^{1/2}`, as in `top_terms_le` and
`projMacro_transport_term_le`. Reason (paper gap): at `|α| = k`, `β = 0`, BCGJVY treat `D_{α,0}g` as
micro, which it is not; the leftover `⟨V·∇_X D_{α,0}F_M, P_M D_{α,0}g⟩` is handled by one
`X`-integration by parts and the micro condition of `g` (`micro_moment_eq`, `rest_sq_le`, cf.
`TopTerms.lean`), which produces the lower-order norms `‖D_q g‖_{Y_{Λ,η}}`, `|q| ≤ |α| + |β|`.
The summed estimate `macro_transport_estimate` is unchanged (`yCoeff_le_of_le`, `ν ≤ 1`). -/
theorem macro_transport_term_le (hQ : TransportAdmissible Q B.r) (k : ℕ) (α β : MI)
    (hk : α.abs + β.abs ≤ k) (η : ℝ) :
    ∃ A : ℝ, ∀ B', B.Sibling B' → ∀ s, 0 ≤ s → ∀ W, IsMacroRegular η W → ∀ g,
      IsPhaseRegular η g → B'.projMicro s g = g →
      |(∫ X, bracket X ^ η * ∫ V, B'.Dab Wt s α β (B'.projMicro s (freeTransport (B'.FM s W))) X V *
          B'.Dab Wt s α β g X V) -
        (if α.abs = k ∧ β = 0 then ∫ X, bracket X ^ η * ∫ V,
          freeTransport (B'.Dab Wt s α 0 (B'.FM s W)) X V * B'.Dab Wt s α 0 g X V else 0)| ≤
        A * √(∑ q ∈ miPairs (min (α.abs + β.abs + 1) k),
          (YNormSq η (B'.Dab Wt s q.1 q.2 (B'.FM s W))).toReal) *
          √(∑ q ∈ miPairs (α.abs + β.abs),
            (B'.YLamNormSq Q s η (B'.Dab Wt s q.1 q.2 g)).toReal) :=
  MacroTr.macro_transport_term_le_mt B Q Wt hQ k α β hk η fun α' β' =>
    B.lintegral_dd_bound_le Q Wt hQ α' β' η

/-- The top-order cross term of (6.8d):
`Σ_{|α|=k} |α|!/α! ∬ (V·∇_X) D_{α,0} F̃_M · D_{α,0} F̃_m ⟨X⟩^η`. -/
def crossTop (s : ℝ) (k : ℕ) (η : ℝ) (FMt g : PhaseFn) : ℝ :=
  ∑ p ∈ miPairs k, if p.1.abs = k ∧ p.2 = 0 then
    ((p.1.abs.factorial : ℝ) / p.1.fact) * ∫ X, bracket X ^ η *
      ∫ V, freeTransport (B.Dab Wt s p.1 0 FMt) X V * B.Dab Wt s p.1 0 g X V
  else 0

/-- **BCGJVY Theorem 6.3, (6.8d)**: `−⟨P_m[V·∇_X F̃_M], F̃_m⟩_{Y^k_η} = O_k(ν^{−1/2}
‖F̃_m‖_{Y^k_{Λ,η}} ‖F̃_M‖_{Y^k_η}) − crossTop`; the cross term is treated in §7. -/
theorem macro_transport_estimate (hQ : TransportAdmissible Q B.r) (k : ℕ) (η : ℝ) :
    ∃ C : ℝ, ∀ ν, 0 < ν → ν ≤ 1 → ∀ B', B.Sibling B' → ∀ s, 0 ≤ s → ∀ W, IsMacroRegular η W →
      ∀ g, IsPhaseRegular η g → B'.projMicro s g = g →
      |-B'.YkInner Wt s ν k η (B'.projMicro s (freeTransport (B'.FM s W))) g +
          B'.crossTop Wt s k η (B'.FM s W) g| ≤
        C * ν ^ (-(1 / 2 : ℝ)) * B'.YkLamNorm Q Wt s ν k η g *
          B'.YkNorm Wt s ν k η (B'.FM s W) := by
  have hterm := fun p : MI × MI => fun hp : p ∈ miPairs k =>
    B.macro_transport_term_le Q Wt hQ k p.1 p.2 (mem_miPairs_iff_ml.1 hp) η
  choose A hA using hterm
  set At := ∑ p ∈ (miPairs k).attach, |A p.1 p.2|
  have hAt : 0 ≤ At := Finset.sum_nonneg fun p _ => abs_nonneg _
  refine ⟨At * k.factorial * (miPairs k).card,
    fun ν hν hν1 B' hB s hs W hW g hg hm => ?_⟩
  set f : PhaseFn := B'.projMicro s (freeTransport (B'.FM s W))
  set c : MI × MI → ℝ := fun p : MI × MI => yCoeff ν k p.1 p.2
  set n : MI × MI → ℝ := fun q : MI × MI => (YNormSq η (B'.Dab Wt s q.1 q.2 (B'.FM s W))).toReal
  set l : MI × MI → ℝ := fun p : MI × MI =>
    (B'.YLamNormSq Q s η (B'.Dab Wt s p.1 p.2 g)).toReal
  set I : MI × MI → ℝ := fun p : MI × MI => ∫ X, bracket X ^ η * ∫ V, B'.Dab Wt s p.1 p.2 f X V *
    B'.Dab Wt s p.1 p.2 g X V
  set T : MI × MI → ℝ := fun p : MI × MI => if p.1.abs = k ∧ p.2 = 0 then ∫ X, bracket X ^ η * ∫ V,
    freeTransport (B'.Dab Wt s p.1 0 (B'.FM s W)) X V * B'.Dab Wt s p.1 0 g X V else 0
  have hc : ∀ p : MI × MI, 0 ≤ c p := fun p => yCoeff_nonneg_ml hν k p.1 p.2
  have hn : ∀ q : MI × MI, 0 ≤ n q := fun q => ENNReal.toReal_nonneg
  have hl : ∀ p : MI × MI, 0 ≤ l p := fun p => ENNReal.toReal_nonneg
  have hN2 : B'.YkNorm Wt s ν k η (B'.FM s W) ^ 2 = ∑ q ∈ miPairs k, c q * n q := by
    rw [YkNorm, Real.sq_sqrt ENNReal.toReal_nonneg, YkNormSq, ENNReal.toReal_sum fun q _ =>
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (B'.YNormSq_Dab_FM_lt_top Wt hW hs _ _).ne]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hc q)]
  have hL2 := (B'.YkNorm_sq_eq Q Wt hg hs hν k).2
  set N := B'.YkNorm Wt s ν k η (B'.FM s W)
  set L := B'.YkLamNorm Q Wt s ν k η g
  have hN : 0 ≤ N := B'.YkNorm_nonneg_ml Wt _ _ _ _ _
  have hL : 0 ≤ L := B'.YkLamNorm_nonneg_ml Q Wt _ _ _ _ _
  -- the cross term is the top-order part of the pairing
  have hcross : B'.crossTop Wt s k η (B'.FM s W) g = ∑ p ∈ miPairs k, c p * T p := by
    unfold crossTop
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [T, c]
    split_ifs with h
    · simp [yCoeff, h.1, h.2, FMAux.miabs_zero]
    · rw [mul_zero]
  have hterm : ∀ p ∈ miPairs k, c p * |I p - T p| ≤
      At * (√(k.factorial : ℝ) * ν ^ (-(1 / 2 : ℝ)) * N) * (√(k.factorial : ℝ) * L) := by
    intro p hp
    have h1 := hA p hp B' hB s hs W hW g hg hm
    have hsub : c p * ∑ q ∈ miPairs (min (p.1.abs + p.2.abs + 1) k), n q ≤
        k.factorial * ν⁻¹ * N ^ 2 := by
      rw [hN2, Finset.mul_sum, Finset.mul_sum]
      calc ∑ q ∈ miPairs (min (p.1.abs + p.2.abs + 1) k), c p * n q
          ≤ ∑ q ∈ miPairs (min (p.1.abs + p.2.abs + 1) k),
              (k.factorial : ℝ) * ν⁻¹ * (c q * n q) :=
            Finset.sum_le_sum fun q hq => by
              rw [← mul_assoc]
              exact mul_le_mul_of_nonneg_right (yCoeff_le_of_le_succ hν hν1 hp
                ((mem_miPairs_iff_ml.1 hq).trans (min_le_left _ _))) (hn q)
        _ ≤ ∑ q ∈ miPairs k, (k.factorial : ℝ) * ν⁻¹ * (c q * n q) :=
            Finset.sum_le_sum_of_subset_of_nonneg (fun q hq => mem_miPairs_iff_ml.2
              ((mem_miPairs_iff_ml.1 hq).trans (min_le_right _ _)))
              fun q _ _ => mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
                (inv_nonneg.2 hν.le)) (mul_nonneg (hc q) (hn q))
    have hsubL : c p * ∑ q ∈ miPairs (p.1.abs + p.2.abs), l q ≤ k.factorial * L ^ 2 := by
      rw [hL2, Finset.mul_sum, Finset.mul_sum]
      calc ∑ q ∈ miPairs (p.1.abs + p.2.abs), c p * l q
          ≤ ∑ q ∈ miPairs (p.1.abs + p.2.abs), (k.factorial : ℝ) * (c q * l q) :=
            Finset.sum_le_sum fun q hq => by
              rw [← mul_assoc]
              exact mul_le_mul_of_nonneg_right (yCoeff_le_of_le hν hν1 hp
                (mem_miPairs_iff_ml.1 hq)) (hl q)
        _ ≤ ∑ q ∈ miPairs k, (k.factorial : ℝ) * (c q * l q) :=
            Finset.sum_le_sum_of_subset_of_nonneg (fun q hq => mem_miPairs_iff_ml.2
              ((mem_miPairs_iff_ml.1 hq).trans (mem_miPairs_iff_ml.1 hp)))
              fun q _ _ => mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (hc q) (hl q))
    have hAk : |A p hp| ≤ At :=
      Finset.single_le_sum (f := fun p : {x // x ∈ miPairs k} => |A p.1 p.2|)
        (fun q _ => abs_nonneg _) (Finset.mem_attach _ ⟨p, hp⟩)
    calc c p * |I p - T p|
        ≤ c p * (|A p hp| * √(∑ q ∈ miPairs (min (p.1.abs + p.2.abs + 1) k), n q) *
            √(∑ q ∈ miPairs (p.1.abs + p.2.abs), l q)) :=
          mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.sqrt_nonneg _))
            (Real.sqrt_nonneg _))) (hc p)
      _ = |A p hp| * √(c p * ∑ q ∈ miPairs (min (p.1.abs + p.2.abs + 1) k), n q) *
            √(c p * ∑ q ∈ miPairs (p.1.abs + p.2.abs), l q) := by
          rw [Real.sqrt_mul (hc p), Real.sqrt_mul (hc p)]
          have := Real.mul_self_sqrt (hc p)
          linear_combination (|A p hp| *
            √(∑ q ∈ miPairs (min (p.1.abs + p.2.abs + 1) k), n q) *
            √(∑ q ∈ miPairs (p.1.abs + p.2.abs), l q)) * this.symm
      _ ≤ At * √((k.factorial : ℝ) * ν⁻¹ * N ^ 2) * √((k.factorial : ℝ) * L ^ 2) := by
          have hAt0 : 0 ≤ At := (abs_nonneg _).trans hAk
          exact mul_le_mul (mul_le_mul hAk (Real.sqrt_le_sqrt hsub) (Real.sqrt_nonneg _) hAt0)
            (Real.sqrt_le_sqrt hsubL) (Real.sqrt_nonneg _)
            (mul_nonneg hAt0 (Real.sqrt_nonneg _))
      _ = At * (√(k.factorial : ℝ) * ν ^ (-(1 / 2 : ℝ)) * N) * (√(k.factorial : ℝ) * L) := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hN, Real.sqrt_mul (Nat.cast_nonneg _),
            Real.sqrt_inv, Real.rpow_neg hν.le, ← Real.sqrt_eq_rpow,
            Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq hL]
  have hY : B'.YkInner Wt s ν k η f g = ∑ p ∈ miPairs k, c p * I p := rfl
  rw [hY, hcross, neg_add_eq_sub, ← Finset.sum_sub_distrib]
  calc |∑ p ∈ miPairs k, (c p * T p - c p * I p)|
      ≤ ∑ p ∈ miPairs k, c p * |I p - T p| := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq (Finset.sum_congr rfl fun p _ => ?_))
        rw [← mul_sub, abs_mul, abs_of_nonneg (hc p), abs_sub_comm]
    _ ≤ ∑ p ∈ miPairs k, At * (√(k.factorial : ℝ) * ν ^ (-(1 / 2 : ℝ)) * N) *
          (√(k.factorial : ℝ) * L) :=
        Finset.sum_le_sum hterm
    _ = At * k.factorial * ((miPairs k).card : ℝ) * ν ^ (-(1 / 2 : ℝ)) * L * N := by
        rw [Finset.sum_const, nsmul_eq_mul]
        have := Real.mul_self_sqrt (Nat.cast_nonneg (α := ℝ) k.factorial)
        linear_combination (At * ((miPairs k).card : ℝ) * ν ^ (-(1 / 2 : ℝ)) * L * N) * this

end Background

end KineticTheory.Implosion
