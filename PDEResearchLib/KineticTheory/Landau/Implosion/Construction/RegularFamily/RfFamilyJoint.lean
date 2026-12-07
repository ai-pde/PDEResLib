import PDEResearchLib.KineticTheory.Landau.Implosion.Construction.RegularFamily.RfFamilyCalc
import PDEResearchLib.KineticTheory.Implosion.Calculus.SymbolCalculusTime
import PDEResearchLib.KineticTheory.Implosion.Calculus.ScalingTransfer
import PDEResearchLib.KineticTheory.Implosion.MicroLinear.Helpers

/-!
# Regular families: joint smoothness of the macroscopic coefficients

Auxiliary for `rf_FE_family` (`Reformulation.lean`). For a regular family `G` the coefficients
`cᵢ(s, X) = ⟨G(s, X, ·), Φᵢ(s, X, ·)⟩_V` (`rfCoef`) are jointly `C^∞` in `(s, X)`
(`rf_contDiff_coef`). Proof: the change of variables `V = Ū(X) + C̄_s(X) W` gives
`cᵢ(s, X) = C̄_s(X)^{3/2} ∫ G(s, X, Ū(X) + C̄_s(X) W) (pᵢµ^{1/2})(W) dW` (`rfCoef_eq`), a smooth
function of `(s, X, Ū(X), C̄_s(X))` composed with the moment
`(s, X, U, a) ↦ ∫ G(s, X, U + aW) (pᵢµ^{1/2})(W) dW`; the latter is `C^∞` by differentiation under
the integral (`PhaseSpace.LocDom`): the integrand is `G` composed with a linear map of norm
`≤ 1 + |W|`, whose derivatives are bounded (`rf_norm_iteratedFDeriv_jtT_le`), against a Gaussian.
-/

open MeasureTheory Real Set Filter Topology
open scoped ENNReal ContDiff

noncomputable section

namespace KineticTheory.Landau.Implosion

open KineticTheory.Implosion
open PDEResLib (bracket bracket_pow_mul_exp_le norm_le_bracket one_le_bracket)

/-- The macroscopic coefficient `cᵢ(s, X) = ⟨G(s, X, ·), Φᵢ(s, X, ·)⟩_V` of a family. -/
def rfCoef (B : Background) (G : ℝ → PhaseFn) (i : Fin 5) (s : ℝ) (X : Vel 3) : ℝ :=
  pairV (G s X) (B.basis i s X)

/-- `∫ f(U + cW) dW = c⁻³ ∫ f`. -/
theorem rf_integral_affine (f : Vel 3 → ℝ) {c : ℝ} (hc : 0 < c) (U : Vel 3) :
    ∫ W, f (U + c • W) = (c ^ 3)⁻¹ * ∫ V, f V := by
  have h := Measure.integral_comp_smul (μ := (volume : Measure (Vel 3))) (fun x => f (U + x)) c
  rw [finrank_euclideanSpace_fin] at h
  rw [h, integral_add_left_eq_self (fun x => f x) U, smul_eq_mul, abs_of_pos (by positivity)]

/-- **Change of variables** `V = Ū + C̄_s W` in the coefficients. -/
theorem rfCoef_eq (B : Background) (G : ℝ → PhaseFn) (i : Fin 5) (s : ℝ) (X : Vel 3) :
    rfCoef B G i s X = B.Cs s X ^ (3 / 2 : ℝ) *
      ∫ W, G s X (B.Ubar X + B.Cs s X • W) * refBasis i W := by
  have hC := B.Cs_pos s X
  set C := B.Cs s X with hCdef
  have h := rf_integral_affine (fun V => G s X V * B.basis i s X V) hC (B.Ubar X)
  have e : ∀ W, G s X (B.Ubar X + C • W) * B.basis i s X (B.Ubar X + C • W) =
      C ^ (-(3 / 2) : ℝ) * (G s X (B.Ubar X + C • W) * refBasis i W) := by
    intro W
    rw [SymCalcT.basis_eq_rpow]
    have hv : B.Vring s X (B.Ubar X + C • W) = W := by
      simp only [Background.Vring]
      rw [add_sub_cancel_left, smul_smul, ← hCdef, inv_mul_cancel₀ hC.ne', one_smul]
    rw [hv, ← hCdef]; ring
  simp only [e] at h
  rw [integral_const_mul] at h
  unfold rfCoef pairV
  set I := ∫ W, G s X (B.Ubar X + C • W) * refBasis i W
  have hC3 : (C ^ 3 : ℝ) ≠ 0 := by positivity
  have key : ∫ V, G s X V * B.basis i s X V = C ^ 3 * (C ^ (-(3 / 2) : ℝ) * I) := by
    rw [h]; field_simp
  rw [key, ← mul_assoc, ← Real.rpow_natCast, ← Real.rpow_add hC]
  norm_num

/-! ### The moment `(s, X, U, a) ↦ ∫ G(s, X, U + aW) (pᵢµ^{1/2})(W) dW` -/

/-- The linear map `((s, X, U), a) ↦ (s, X, U + aW)`. -/
def rfLW (W : Vel 3) : (ℝ × (Vel 3 × Vel 3)) × ℝ →L[ℝ] ℝ × (Vel 3 × Vel 3) :=
  ContinuousLinearMap.fst ℝ (ℝ × (Vel 3 × Vel 3)) ℝ +
    (ContinuousLinearMap.snd ℝ (ℝ × (Vel 3 × Vel 3)) ℝ).smulRight
      ((0 : ℝ), ((0 : Vel 3), W))

/-- `rfLW W q` equals `(q.1.1, (q.1.2.1, q.1.2.2 + q.2 • W))`. -/
theorem rfLW_apply (W : Vel 3) (q : (ℝ × (Vel 3 × Vel 3)) × ℝ) :
    rfLW W q = (q.1.1, (q.1.2.1, q.1.2.2 + q.2 • W)) := by
  obtain ⟨⟨s, X, U⟩, a⟩ := q
  simp [rfLW]

/-- The norm of `rfLW W` is bounded above by `1 + ‖W‖`. -/
theorem rfLW_norm_le (W : Vel 3) : ‖rfLW W‖ ≤ 1 + ‖W‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun q => ?_
  have hw : ‖((0 : ℝ), ((0 : Vel 3), W))‖ = ‖W‖ := by simp [Prod.norm_def]
  calc ‖rfLW W q‖ = ‖q.1 + q.2 • ((0 : ℝ), ((0 : Vel 3), W))‖ := by simp [rfLW]
    _ ≤ ‖q.1‖ + |q.2| * ‖W‖ := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, Real.norm_eq_abs, hw]
    _ ≤ ‖q‖ + ‖q‖ * ‖W‖ := by
        gcongr
        · exact norm_fst_le q
        · exact (Real.norm_eq_abs q.2).symm.le.trans (norm_snd_le q)
    _ = (1 + ‖W‖) * ‖q‖ := by ring

/-- Gaussian times polynomial is integrable. -/
theorem rf_integrable_gauss_poly {b : ℝ} (hb : 0 < b) (n : ℕ) (C : ℝ) :
    Integrable (fun W : Vel 3 => Real.exp (-(b * ‖W‖ ^ 2)) * (C * (1 + ‖W‖) ^ n)) := by
  obtain ⟨K, hK0, hK⟩ := bracket_pow_mul_exp_le (E := Vel 3) n hb
  have hi : Integrable (fun W : Vel 3 => Real.exp (-(b / 2) * ‖W‖ ^ 2)) :=
    integrable_exp_neg_mul_sq_norm (by positivity)
  refine (hi.const_mul (|C| * 2 ^ n * K)).mono' (Continuous.aestronglyMeasurable (by fun_prop))
    (Eventually.of_forall fun W => ?_)
  have hJ1 := one_le_bracket W
  have hJn := norm_le_bracket W
  have h1 : 1 + ‖W‖ ≤ 2 * bracket W := by linarith
  have h2 := hK W
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ (1 + ‖W‖) ^ n)]
  calc Real.exp (-(b * ‖W‖ ^ 2)) * (|C| * (1 + ‖W‖) ^ n)
      ≤ Real.exp (-(b * ‖W‖ ^ 2)) * (|C| * (2 * bracket W) ^ n) := by gcongr
    _ = |C| * 2 ^ n * (bracket W ^ n * Real.exp (-(b * ‖W‖ ^ 2))) := by rw [mul_pow]; ring
    _ ≤ |C| * 2 ^ n * (K * Real.exp (-(b / 2 * ‖W‖ ^ 2))) := by gcongr
    _ = |C| * 2 ^ n * K * Real.exp (-(b / 2) * ‖W‖ ^ 2) := by rw [neg_mul]; ring

/-- `|pᵢ(v)| ≤ 4⟨v⟩²`. -/
theorem rf_abs_refPoly_le (i : Fin 5) (v : Vel 3) : |refPoly i v| ≤ 4 * bracket v ^ 2 := by
  have hJ1 := one_le_bracket v
  have hJn := norm_le_bracket v
  have hJ2 : bracket v ^ 2 = 1 + ‖v‖ ^ 2 := by
    rw [PDEResLib.bracket, Real.sq_sqrt (by positivity)]
  have hk : √kappa ≤ 2 := by
    rw [Real.sqrt_le_left (by norm_num)]; unfold kappa; norm_num
  have hvk : ∀ k : Fin 3, |√kappa * v k| ≤ 4 * bracket v ^ 2 := fun k => by
    rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    have h1 : |v k| ≤ ‖v‖ := by
      have := PiLp.norm_apply_le v k
      rwa [Real.norm_eq_abs] at this
    nlinarith [abs_nonneg (v k), norm_nonneg v, Real.sqrt_nonneg kappa]
  fin_cases i
  · simp only [refPoly]; norm_num; nlinarith
  · exact hvk 0
  · exact hvk 1
  · exact hvk 2
  · simp only [refPoly]
    have h6 : (1 : ℝ) ≤ √6 := by
      rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_le_sqrt (by norm_num)
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < √6), div_le_iff₀ (by positivity)]
    unfold kappa
    have : |5 / 3 * ‖v‖ ^ 2 - 3| ≤ 5 / 3 * ‖v‖ ^ 2 + 3 := by
      rw [abs_le]; constructor <;> nlinarith [sq_nonneg ‖v‖]
    nlinarith [sq_nonneg ‖v‖]

/-- `|pᵢµ^{1/2}(W)| ≤ K e^{−(5/24)|W|²}`. -/
theorem rf_abs_refBasis_le (i : Fin 5) :
    ∃ K : ℝ, ∀ W : Vel 3, |refBasis i W| ≤ K * Real.exp (-(5 / 24 * ‖W‖ ^ 2)) := by
  obtain ⟨K, hK0, hK⟩ := bracket_pow_mul_exp_le (E := Vel 3) 2 (b := 5 / 12) (by norm_num)
  refine ⟨4 * √Background.muConst * K, fun W => ?_⟩
  have e : refBasis i W = refPoly i W *
      (√Background.muConst * Real.exp (-(5 / 12) * ‖W‖ ^ 2)) := by
    rw [refBasis, SymCalc.mu_eq_exp, Real.sqrt_mul SymCalc.muConst_pos.le,
      Real.sqrt_eq_rpow (Real.exp _), ← Real.exp_mul]
    ring_nf
  have h1 := rf_abs_refPoly_le i W
  have h2 := hK W
  rw [e, abs_mul, abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg Background.muConst)
    (Real.exp_pos (-(5 / 12) * ‖W‖ ^ 2)).le)]
  calc |refPoly i W| * (√Background.muConst * Real.exp (-(5 / 12) * ‖W‖ ^ 2))
      ≤ 4 * bracket W ^ 2 * (√Background.muConst * Real.exp (-(5 / 12) * ‖W‖ ^ 2)) := by gcongr
    _ = 4 * √Background.muConst * (bracket W ^ 2 * Real.exp (-(5 / 12 * ‖W‖ ^ 2))) := by
        rw [neg_mul]; ring
    _ ≤ 4 * √Background.muConst * (K * Real.exp (-(5 / 12 / 2 * ‖W‖ ^ 2))) := by gcongr
    _ = 4 * √Background.muConst * K * Real.exp (-(5 / 24 * ‖W‖ ^ 2)) := by ring_nf

/-- **The integrand `G(s, X, U + aW)` is locally dominated** in `((s, X, U), a)`, against the
Gaussian weight. -/
theorem rf_locDom {η : ℝ} {G : ℝ → PhaseFn} (hG : IsRegularFamily η G) :
    PhaseSpace.LocDom volume (fun W : Vel 3 => Real.exp (-(5 / 24 * ‖W‖ ^ 2)))
      (fun (q : (ℝ × (Vel 3 × Vel 3)) × ℝ) (W : Vel 3) => PhaseCalc.jtT G (rfLW W q)) where
  smooth W := hG.1.comp (rfLW W).contDiff
  aesm n p := by
    have hJ : ContDiff ℝ ∞ (fun z : ((ℝ × (Vel 3 × Vel 3)) × ℝ) × Vel 3 =>
        PhaseCalc.jtT G (rfLW z.2 z.1)) := by
      have e : (fun z : ((ℝ × (Vel 3 × Vel 3)) × ℝ) × Vel 3 => PhaseCalc.jtT G (rfLW z.2 z.1)) =
          fun z => PhaseCalc.jtT G (z.1.1 + z.1.2 • ((0 : ℝ), ((0 : Vel 3), z.2))) := by
        funext z; simp [rfLW]
      rw [e]
      exact hG.1.comp (contDiff_fst.fst.add (contDiff_fst.snd.smul
        (contDiff_const.prodMk (contDiff_const.prodMk contDiff_snd))))
    exact (PhaseSpace.continuous_iteratedFDeriv_slice hJ n p).aestronglyMeasurable
  dom n p₀ := by
    obtain ⟨C, hC⟩ := rf_norm_iteratedFDeriv_jtT_le hG n (|p₀.1.1| + 1) p₀.1.2.1 1
    refine ⟨1, one_pos, fun W => max C 0 * (1 + ‖W‖) ^ n,
      rf_integrable_gauss_poly (by norm_num) n _, fun q hq W => ?_⟩
    have hd : ‖q - p₀‖ < 1 := by rwa [Metric.mem_ball, dist_eq_norm] at hq
    have h1 : ‖q.1.1 - p₀.1.1‖ < 1 := lt_of_le_of_lt
      ((norm_fst_le (q - p₀).1).trans (norm_fst_le (q - p₀))) hd
    have h2 : ‖q.1.2.1 - p₀.1.2.1‖ < 1 := lt_of_le_of_lt
      (((norm_fst_le (q - p₀).1.2).trans (norm_snd_le (q - p₀).1)).trans
        (norm_fst_le (q - p₀))) hd
    have hτ : q.1.1 ∈ Icc (-(|p₀.1.1| + 1)) (|p₀.1.1| + 1) := by
      rw [Real.norm_eq_abs, abs_lt] at h1
      constructor <;> linarith [le_abs_self p₀.1.1, neg_abs_le p₀.1.1]
    have hX : q.1.2.1 ∈ Metric.ball p₀.1.2.1 1 := by rwa [Metric.mem_ball, dist_eq_norm]
    have hb := hC q.1.1 hτ q.1.2.1 hX (q.1.2.2 + q.2 • W)
    rw [← rfLW_apply] at hb
    have hcomp : ‖iteratedFDeriv ℝ n (fun q => PhaseCalc.jtT G (rfLW W q)) q‖ ≤
        ‖iteratedFDeriv ℝ n (PhaseCalc.jtT G) (rfLW W q)‖ * ‖rfLW W‖ ^ n := by
      have h := (rfLW W).iteratedFDeriv_comp_right (f := PhaseCalc.jtT G) hG.1 q (i := n)
        (by exact_mod_cast le_top)
      rw [show (fun q => PhaseCalc.jtT G (rfLW W q)) = PhaseCalc.jtT G ∘ rfLW W from rfl, h]
      refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans (le_of_eq ?_)
      simp [Finset.prod_const]
    show _ ≤ max C 0 * (1 + ‖W‖) ^ n
    calc ‖iteratedFDeriv ℝ n (fun q => PhaseCalc.jtT G (rfLW W q)) q‖
        ≤ ‖iteratedFDeriv ℝ n (PhaseCalc.jtT G) (rfLW W q)‖ * ‖rfLW W‖ ^ n := hcomp
      _ ≤ max C 0 * (1 + ‖W‖) ^ n := by
          gcongr
          · exact hb.trans (le_max_left _ _)
          · exact rfLW_norm_le W

/-- **The coefficients of a regular family are jointly `C^∞`.** -/
theorem rf_contDiff_coef (B : Background) {η : ℝ} {G : ℝ → PhaseFn} (hG : IsRegularFamily η G)
    (i : Fin 5) : ContDiff ℝ ∞ (fun p : ℝ × Vel 3 => rfCoef B G i p.1 p.2) := by
  obtain ⟨K, hK⟩ := rf_abs_refBasis_le i
  have hm := (rf_locDom hG).contDiff_moment (φ := refBasis i)
    (SymCalcT.contDiff_refBasis_T i).continuous.aestronglyMeasurable hK
  have hCs : ContDiff ℝ ∞ (fun p : ℝ × Vel 3 => B.Cs p.1 p.2) := B.contDiff_Cs
  have hin : ContDiff ℝ ∞ (fun p : ℝ × Vel 3 =>
      (((p.1, (p.2, B.Ubar p.2)), B.Cs p.1 p.2) : (ℝ × (Vel 3 × Vel 3)) × ℝ)) :=
    (contDiff_fst.prodMk (contDiff_snd.prodMk (B.contDiff_Ubar.comp contDiff_snd))).prodMk hCs
  have e : (fun p : ℝ × Vel 3 => rfCoef B G i p.1 p.2) = fun p =>
      B.Cs p.1 p.2 ^ (3 / 2 : ℝ) * PhaseSpace.moment volume
        (fun (q : (ℝ × (Vel 3 × Vel 3)) × ℝ) (W : Vel 3) => PhaseCalc.jtT G (rfLW W q))
        (refBasis i) ((p.1, (p.2, B.Ubar p.2)), B.Cs p.1 p.2) := by
    funext p
    rw [rfCoef_eq]
    simp [PhaseSpace.moment, rfLW_apply]
  rw [e]
  exact (hCs.rpow_const_of_ne fun p => (B.Cs_pos _ _).ne').mul (hm.comp hin)

/-! ### `F_E` in terms of the coefficients -/

/-- The columns of `F_E` in the coordinates `cᵢ` ((3.12)–(3.13)). -/
def rfW : Fin 5 → Vel 3 × ℝ × ℝ
  | 0 => (0, 1 / kappa, 1 - 1 / kappa)
  | 1 => ((√kappa)⁻¹ • EuclideanSpace.single 0 (1 : ℝ), 0, 0)
  | 2 => ((√kappa)⁻¹ • EuclideanSpace.single 1 (1 : ℝ), 0, 0)
  | 3 => ((√kappa)⁻¹ • EuclideanSpace.single 2 (1 : ℝ), 0, 0)
  | 4 => (0, √6 / (3 * kappa), -(√6 / (3 * kappa)))

/-- `F_E(g) = Σᵢ ⟨g, Φᵢ⟩_V wᵢ`. -/
theorem rf_FE_eq_sum (B : Background) (s : ℝ) {g : PhaseFn} (hg : ∀ X, IsSchwartzFn (g X))
    (X : Vel 3) : B.FE s g X = ∑ i, pairV (g X) (B.basis i s X) • rfW i := by
  rw [B.FE_eq_coords s g X fun j => B.integrable_mul_basis_of_schwartz (hg X) j s X,
    Fin.sum_univ_five]
  have hκ : kappa ≠ 0 := by unfold kappa; norm_num
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · ext k
    simp only [rfW, Prod.fst_add, Prod.smul_fst, smul_zero, zero_add, add_zero, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul]
    ring
  · simp only [rfW, Prod.snd_add, Prod.smul_snd, Prod.fst_add, Prod.smul_fst, smul_eq_mul]
    field_simp
    ring
  · simp only [rfW, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    field_simp
    ring

/-- The `F_E` family of a regular family in terms of the coefficients. -/
theorem rf_FE_family_eq (B : Background) {η : ℝ} {G : ℝ → PhaseFn} (hG : IsRegularFamily η G)
    (s : ℝ) (X : Vel 3) : B.FE s (G s) X = ∑ i, rfCoef B G i s X • rfW i :=
  rf_FE_eq_sum B s (fun Y => (hG.isPhaseRegular s).schwartzFn Y) X

/-- **`F_E` of a regular family is jointly `C^∞` in `(s, X)`.** -/
theorem rf_contDiff_FE (B : Background) {η : ℝ} {G : ℝ → PhaseFn} (hG : IsRegularFamily η G) :
    ContDiff ℝ ∞ (fun p : ℝ × Vel 3 => B.FE p.1 (G p.1) p.2) := by
  have e : (fun p : ℝ × Vel 3 => B.FE p.1 (G p.1) p.2) =
      fun p => ∑ i, rfCoef B G i p.1 p.2 • rfW i :=
    funext fun p => rf_FE_family_eq B hG p.1 p.2
  rw [e]
  exact ContDiff.sum fun i _ => (rf_contDiff_coef B hG i).smul contDiff_const

end KineticTheory.Landau.Implosion

end
